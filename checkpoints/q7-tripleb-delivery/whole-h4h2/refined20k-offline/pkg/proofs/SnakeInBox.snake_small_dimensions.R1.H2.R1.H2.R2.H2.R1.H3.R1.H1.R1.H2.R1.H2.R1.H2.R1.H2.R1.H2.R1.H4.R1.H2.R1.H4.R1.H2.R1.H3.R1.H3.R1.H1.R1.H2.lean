import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf55e3258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13b846)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xbe15c27847)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d613266)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdbdb035e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x104169) (leaf 0x14267d284)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda1341680d)) (.fork (leaf 0x19623c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1025fd260)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcd593242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13f8ce)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x117e2826c)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe6dc6250)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1478de)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x79072)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfc5f13e0)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11f88e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f65727a)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e88d)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x111e1c436)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba372)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14968b288)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xda19416825)) (.fork (leaf 0x11018f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10760740c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd4da2246)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13b66f280)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5563234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11fe38270)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeddd4254)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15e6b5568)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 27 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7)) (.fork (leaf 0x1021f43a86d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf95eb25a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e88c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13c8c8)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x20238440861)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10fe18268)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x145e84286)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xba16c0e81b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x131832)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd159b244)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13866927e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11be3026e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe9dcc252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x157ea8290)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12620c09803)) (.fork (leaf 0x19224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xff5f725e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x120890)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13365f4bc)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec4f89b)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x114e22442)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe3dc037e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14d69328a)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16228448889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10a60d418)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd85a9248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13ee76282)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb956b236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13a844)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1626bd578)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023fc778df)) (.fork (leaf 0x1021e42c839) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf75e725a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc05792f0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde1ac2784b)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10e615266)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdcdb2362)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1438d6)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1035ff260)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13766727e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c6b8c7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1378be)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe7dc838e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x148860)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x640a813024043084)) (.fork (leaf 0x18624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc758730c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x10215d) (leaf 0x13165b27a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc4f897)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x113e2043e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe2dbe37a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x10a16d) (leaf 0x1458da)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a224447889) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10960b414)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd65a5348)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x141852)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x11b806)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x121e3c272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12b826)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x1616bb296)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 44 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5b036)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12d653278)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e440879)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615429813) (leaf 0x110e1a432)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdfdb836e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144858)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda17426845) (leaf 0x105e04406)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a66d280)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb355f2bc)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11de34270)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12a824)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15b6af292)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 31 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1322240c809)) (.fork (leaf 0x11e23445883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1005f93f0)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1346614c0)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee39c5b8a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1368bc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1288a0)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x14fe9828c)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d41c835)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1338b6)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12581a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1428d4)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbc5712e0)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x125643484)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12c8a8)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1656c3298)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1021e43b875) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d82a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbf57723a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2684b)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10de14266)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdc5b1360)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x142e7e284)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2744688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x102dfe260)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xce595242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x136e6627e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668c5)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x118e2a26c)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe75c738c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x153ea028e)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 26 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x610a212422843084)) (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc6d8623e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13065927a)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2d44e895)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11361f26a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe25bd24e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x149e8c288)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224447889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x108e0a264)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd5da4246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x103163) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb6565234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1398c2)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xee5d53a8)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x15eeb656a)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0x1021f43685d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12e8ac)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc357f23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c651278)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc33863)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110619430)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xdf5b736c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x146685286)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x15687c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x105603262)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd1d9c336)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe619431843) (leaf 0x140850)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb255d2b8)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x138840)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xeadce252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15a6ad292)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18620c21803)) (.fork (leaf 0x19226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xffdf825e)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xca58d240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x133e604be)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3945a8a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x115623444)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14685c)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a22c448889) (leaf 0x63e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ae0e41a)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd95ab248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x13f6774ec)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x124e42274)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf25dd256)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14c8e8)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 40 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf85e925a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc157b2f4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a64d276)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc2a853)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xae15429813) (leaf 0x134838)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdd5b3364)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x145683286)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2744888d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x103e00260)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122894)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x137e6827e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8d3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11ae2e26e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1298a2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x156ea6290)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfedf625e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc8589310)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132e5e27c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c5b897)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x114621440)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe35bf37c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14ce9228a)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x109e0c416)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x124898)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xb8569236)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122e3e272)) (leaf 0x3a43c86d0d61a630849052))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf05d9256)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x161ebc576)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 14 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 32 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x6a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfbdf025c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13d84a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc4087f)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11161b434)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe05b9370)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x148e8a288)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14227c1081f)) (.fork (leaf 0x15e27c4780f) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x106e06262)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13ae6e280)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11ee36270)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xecdd2254)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15deb4294)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 39 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0x19623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1308b0)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x121812)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x134e624c2)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de3ac578ab)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11762726c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe65c5250)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x150e9a28c)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x20230440841)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ce12266)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdb5af24a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x141e7c284)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x165ec4586)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x106a0b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x13b8c6)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xde19c27847)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe214427811) (leaf 0x10d613424)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xdc5b124a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1025fd3f8)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcdd94242)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13666527e)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2ec5b8b3)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11862926c)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe75c7250)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x15369f28e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2102202402803004)) (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfcdf225c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc658523e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12fe5827a)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2bc4f88f)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1358ba)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12781e)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14968b514)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a29416825)) (.fork (leaf 0x12223c46889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1328b4)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd55a3246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x139842)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d5254)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15eeb6294)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 43 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x87)) (.fork (leaf 0x1021f43a85d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e82c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc2d7e23c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12be50278)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc32863)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x110619268)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x145e84506)) (leaf 0x1f63b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1318b2)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd1d9c244)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1386694d0)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11c63126e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1498e2)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14620c11803)) (.fork (leaf 0x15226444809) (leaf 0x152874))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f73ec)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xc9d8c240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x133e6027c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da394568a5)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11562326a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe45c124e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14d693524)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a228448889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10ae0e264)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd8daa248)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13f677282)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0xb9d6c236)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13a8c4)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf1ddc256)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14c868)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10613f) (leaf 0xf7de825a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba16c2a853)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10e615428)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b324a)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x144e82286)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xea1541a815)) (.fork (leaf 0x15a2744888d) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x122814)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1376674cc)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3ac668cb)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11a62d26e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x129822)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1488e0)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x18628c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfe5f525e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc7d8830e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x10915d) (leaf 0x13e84c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c4f897)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11462126a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe35bf24e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14c69128a)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14224446889) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x124818)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb7d68236)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12263d272)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12b8a6)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x161ebc296)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfb5ef3dc)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12de54278)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023f44087d)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11161b268)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1448d8)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1422741081d)) (.fork (leaf 0x15e27c4788b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x106605262)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a66d4d8)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11a804)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e635270)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14a864)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 39 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x15222414809)) (.fork (leaf 0x13623445883) (leaf 0x153876))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x130830)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x134e6227c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x116e2626c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe5dc4250)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x15069928c)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc1c837)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10c611266)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12589a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x14167b284)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x125e44274)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf3de0258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x165ec4298)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021e43a859) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbfd782ee)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x128e4a276)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe16c2784b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10de14426)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb224a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x142e7e4fa)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xba1540e815)) (.fork (leaf 0x19a2744688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xced96242)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x136e664ca)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3946a8c5)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13783e)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe7dc8250)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1546a128e)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2402803004003004)) (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f82e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758723e)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x130e5a27a)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3544e895)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x113e2026a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x10616d) (leaf 0x149e8c516)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16224447889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10960b264)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd5da4346)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x105163) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb6d66234)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12163b272)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeedd63aa)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14b866)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5702e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfadee25c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc357f2fc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12ce52278)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023c440871)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x110e1a268)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x146685508)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2444788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x105e04262)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1408d0)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1388c0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeb5cf252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15aeae292)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12222408809)) (.fork (leaf 0x1922a444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xffdf83ee)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13466127c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de39c578a7)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13683c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x128820)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1468dc)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xee1cc1b833)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x133836)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd9dac248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x142854)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd702de)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x125643274)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12c828)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x164ec2298)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x85)) (.fork (leaf 0x104a07) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11e80c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13c848)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee1cc2b853)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1348b8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12681c)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x145683504)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xee15c1b817)) (.fork (leaf 0x19a2b44888d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x103e003fe)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd0d9a244)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e684ce)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe95cb252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1576a7290)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11620c05803)) (.fork (leaf 0x15224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf63ea)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13365f27c)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14227c4e89b)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x114e2226a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe3dc024e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14ce92522)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10a60d264)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd7da8248)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13e675282)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xb8d6a236)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12363f272)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf0dda256)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1626bd296)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150870))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfbdf03de)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13d8ca)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2b44e88d)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x111e1c268)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x148e8a512)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7a0d416825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x107607262)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd45a1246)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13ae6e4da)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb4d62234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f637270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xed5d3254)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x15e6b5294)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0x15623c45883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x101dfc260)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x121892)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13f84e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac5d8ab)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11762744c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5388)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14785e)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xea1942a845)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ce12422)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdbdb024a)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x141e7c4f6)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf4de2258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14d86a)) (leaf 0x2023f47a8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d413d847e8d6b319463a45678ace2bba359c56715d91ac62b38aea8d5f159c57446ad8ace2b9a277c4ef14051aae2778a008d5313bc4ff46a789de27f2352c4ef13f513e627c89f48d4313e44f9468389f227c2340c4f913dd19fe27c89ec8a47148c4eb467d8a46275233dc52313a519e629189d08cef148c4e746758016271a339c55f12e918f62af89728c5b157c4b846278abe25ba312c52512a5155e2ab89428bf3155c4a045598ab224d22b0c5591265144649285610a22245a2f6c561122517ae40986a08a7b203c29e445f9026117a03ec81100f901a640680688bc30c8c40f45dd86320c1a14fc29f08f514562a385b08a27144c28a882c8baf1a4c3c487688adf1a4c3c486b88123024423d456996022c0c118c2311035159e571800115c91596304860b0c1a183c24086e10dc620b22adc13b102d03be408855501dd154e3e588170086206a293c8150b36227c2cc449592962534033c49500ce2072291c9cb095a273227cc9e913d6155227bc9d910c6276a278ca05140e044e089811b102a15bc40b44ef93ee12c44fc4211937226dc42d898e817702ec4d1400b801626cc4d184eb001615742af89b3042225944ba89870016157c29289b3042226d44cd899d131e260c4b9856512c513ae4bc885912f508464d1895b109a2572005c5670422157c4bb855d12d2156c4ac8557129213c427784f709f2148c275800b18e631c446c400b8016239a275c4eb11e9148e29388fe89f3148c48644f789f22472277c4ef125913c62a9893a8423157c2ae85250aae15644c5898d12f625d44b2896712ba25544a1893509e2144427b8915122e24444828211120513c649284f11241159e2af855d0a4a267c4d0898f0ac6261c4ba89670acb254c4a588491299158e4c7897910a625ea2b0c561120212a4481456189ee24122afc96b095e25b22aec5250ab6255a292c55d0abe149428884f7124e24a44908915122e244448282071205157e2ac89368abb155c4a2455b8ab615642a989388ab7155c4a34559925e000c4984557927a12ac49f455389de149449544ef89f213bc48d44f98a4613e448545238a4e148c47e45278a4e154c6388c6f11ad154e00588e48a4f13ac479452589de144448c44ef89f213bc48444f98a4613e447d45238a4614946378c6d11a9149600588e28a4713ac478451189de13dc48344ef89f213bc47c44f989f214446368c6b11a5144600588e089f313ac47744f789de23dc27b84f918d2319c46744f98016237227bc4eb11d513be27784f718d631a446844f78016237a277c8ed09d72044474400b901a236a004c009113a002a25cc0091136002a25bc0091132002a25ac009112e002a259c0091122002a003c00910fa002a002c005107a001a258c0051076001a257c0051072001a001c005106e001a000c001106a000a256c0011066000a255c0011062000a254c001105e000a240c813101e20a223fc811101a209a23ec80f1026209223dc80d1022208a23cc809001511d6403800a88e7201400544719006002a237c7ff001511b63fe800a88d71fcc00544698fa2002a233c759001511963ab800a88c71adc00344498d6a001a220c6b3000d10fe3588006887b1abc003443b8d5a001a21cc6ab000d10de3548006886b1a9c00344338d06000a218c681000510be33f8002885b19f4001442b8cf6000a214c6770015109e2b48006884b159c00344238aca001a210c563000d10762b080068837157c00344198aba001a20ac55b000d104e2ac80068823155c00344098a4e000a203c525000510162918002880312e400343ff896e001a1e2c4b5000d0f0e2598006878312c40034375895e001a1a6c4ad000d0d2e2558006869312a400343478902000a1a2c47f00050d0623e800285f311ec00142f188f2000a164c475000d0a56239800684e711c4003423988de001a11bc46d000d08d62358006846711a4003421d88ce001a10dc465000d08662318006842f11040014215887e000a109c43d0005084621d8002840f10e40014203800e10dc00241fd800e10d400241f7800e10cc00241a9800e10c400241a7800e10bc00241a5800e10b400241a3800610ac00041a1800610a4000419f8006109c000419d8006109400041978006108c0004195800610840004185883a00220c1c41b001105ae20c800882cf1054004413188120022080c405001103fe1e1800881fb0f0400440fb868e002207cc345001103de11c800481eb08dc00240eb846a0012067c2330009033610d80008197086400040c9842e0002063c213001103161088008818703fc00240c181fa001205fc0fb000902f607c8004817303dc00240b781ea0012049c0cf000102460668000811f032c000408d81920002045c0c7000102260628000810f024c0024085811e0012041c08d000901ee045800480b702240024059810e001202bc08500090156041800480a7016c000405180b20002027c0570001013602a800080970144002404980960012023c049000900ce0238004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x276496862d1346047c31689a3125a02742ac899512fa189c28d84950bf2158448f85ed121e20fc488411f931e264c2758558813b25e404e897a815f047c40a40ab815e02ac23d49338c9a124c26e487d90fa20522ddc45110f901a603380688b6728ec2dd8a3c8a2b205c2db85148b5b205c2d985ad0b721202498c7cb12471ea446587a2923f247c491462d8c5a26aa48ac915187124be48a8c36925b18b44d64495892a253a28dc51b12bd1c0640e86970e961c022d5c5ab102d0a4e059816f05251f3660a87cd182d09f65aa827d16ad0a4e2558293027524ae5468611151d1cb65cc872d173524a65468617151d249e2e1815f0902001423f4925959219c4563485195362a34547887a860b207c1828851061d24863c983d8910b02c40ed41418282205a439c665102d2176144830a8fa30c2c44283048ceb1f44410432f903e0c4c197830e8c7b04440f081d88c4b0ebc08483908ac715cc2bc847c8abf079c0e9455d830205fc23d4339866e0ce429dc4a509f5149643988208a47205c2a885a889f304440e944f7846a0a5436742fd85fa1cb440e426d84da206a277c5870b1211f2221c4a9088513962c1857d08f9037e06f853b1029024e04980cd08f5133e2a4860b0bfd0b9e3db890485c70b9c171882a81772d541438b56801713dc42e84ef09f2155c4f385230c7a189400585250aba157c4e389b7139225e42b180bb12f626e4267894c8177254c4b380bb12f626e4272895c817725d44b189731312266c05d89ae8c4b18944c186750422265a31ec675042218f44cd89b10016272242ec4f1142113de5128a2310ba284c27b8a1490bb155c4f186a10d5619f62788a0e8aaf19f442e862d1362155c31e899c90bb271431689ab1346270c4dc885d136d18b62ab8999132e158c2acc51112fd155e2888625130914463168921124a155c2ac891f0a21249624a89509243146c4b0491f90362494490845d123d249640b8921008a247a003cad5000e2b5a48ecb0f000a2c4248dc81b163a207c1278b1e92332efc19f8bc0922f302c3e08c0c922b30d41f68c32901b315425c8c568ce731740048c5e8c7b18944c486730a3615744b246258c7a203424a8624901b146c4b145218aa2199430141c1951a0704547451b92b6129c4ae413d936e26e4290851b090100e6229880d007104ee030805c8173205c09d80b9027909261148249043d244e225859c8e8f151c2d747418e8e1d0441648e18002090c470490d88921202470c221043d0c8e191831911c21372485c7b90f4d242625e84bf08f9241e3db87a6918f1da4463876a8dff1bfc40e45ad902e16a420985ac80e701cc23f473d97322e6c175873d10390a7e14d829e920b1e9445e87aa87a70f4c4104903902a04441cc81208b2f165c40a49018556207a1f6c3ed104123fe27f88ef11fb142424048fb9096063247cc81501b6051409240a38356036c0c7409f813e028c23d48f786c20d7c23d439787260e5c41548f590360cfc13848f38dbe1b9424048f1903a1c14463870691df13fc1a584fa8a3f1c0440e451d835a11fa28cc51d0a3e20b228bc78b0f0e1e143c484810a2e146441648ed97e61e345fa48eb8e721cfc24048e98f6e1aec3d24845831221140c645a98b52205a473c1ff020a07522e4c48909b1171e2e485c71059239605c847e91c71864309882c90cb219409f48e1891e207246fc6bb0da109ae135881a91bb290452b48db951a06c454747098e122072178c2f1080e11f2441c34f1105236621684330da1235e29885288ebb1b6c3ae48d586920f0428048d3983e12d4610487590ea074a417c1f9105d0bae5cc82eb17351d76286875c9053193c414488b85160f4a184c81f0612222c18248d18ada1e9a467cb73170922ee5e484b31795225e61f88969163207c14e8304913b0d641e6488d911a0f5244dc353079d22662428480906f20dc6244897906e311a41cc839103922463c3878510590cfe19f881a91070f9c1eb487387ae21cc1e6487990f2140243fc43f08921b3a438c1d510e2074243ec64f0982136a43cc8a30a05216e40a864f10b5218e305860490b715dc42cc8150b2e106c2ca484f909e205242bc3311035214e25e8482909f10942108592909b14d42404307860e207a424c3eb107b05a41e9483b8ba614a241ac3eb07a50ef63f68834810303bc04080f3877a03ca41cc2bf10fe0b0241bcc43096e311241ac5510bf513f627d88af09f920ce32784c109b120c62bb87a8900f201c40f482f82f207420a1c143102d20a632f882782e2074a412c305103d208e26c88af09ad2066184881e902720542ca88bb0b25203e40f87490ea22074148830690130ffc2318480900f1d243a8881d05120c323adc75b1039201640d826f110609aa137c26f1035102e25b840a90070cdc40d47fd902a193c2bb87fc87a30f4441047ff8d161b423fec81508a21efc2ca4241848208ec23d47f383c605c40eb42e5895a14bc2b9852882c30ba4172847e82bb0584415815d028e16aa0b0c14b02c216aa3e9c13d102d1f461fd83cc8eb31ca43ac4793854e0aa423d475b85321c143acc72b090116ce40b85b3116e16b23abc3fd07991b8e34a87890ecd1b8637386e908f91ae61e6843d854a0a8c23d4299903a1c0421e8704851f0a4c147847a852f0a6414b847a8d6f) (ReplayFast.packedGroup 6 0x262614a823909b5261e283848d09b90c8e4b68972814b0c84283832281430284052847a930b1524301415582f205524c1c7b10f5511ae235882c90c320543168861024d260641083fd0a49212641083fd109125fe41083ed02d20f4a221c447088515ee2bf857b08f901e6253807909f515d60fc81da8ae315d42b8847c92fb0354081880092ef12c40b045198ae214624bac48f0a0e1372431c54910c525ce3b6876b0d2625c629b8480887f1dac21f876492df126430689278c0a22e43004155814e249a0a7c14f02aa05824b6c7890f161202432c81710ca1f4a016c02d014a041c015496b845a087a441c88310410226045808907992126424882082f720841fe83cd02fa05ec23d4969828a05240b0496786ba0d6c23d4867823a219c0574965828a052423f493586ae0f9c1ec492783f2079c08281da923f1324241491d885e1dea48dc4310ef5245e5d08ba305d62e345bb8b7c922b2dec5c5491396b22db2003c007168924465978b44921f2cbc5a546ad8d5a246a47dca93154d234e5498aac907719fc53e480d94ce29f2401ca67150513c62788a5688c3118451947fb943228ca33cc461145917b650c8a2c8ad315a448f8b5a8ad3001c48e8b46800f15a42f68679000e2be22b4c569166117b63ae85ed122e2afa3aec6a512262aa2352c6a312222a52351c67f121e29fa33fc67f11f629a233fc4f111a62962278c4b30d4a290a259c4610cfe28ba230c67709e2286a207c74509661d72206c5c102b6249a201c57b095a1534299883a86871fec351420f8ff61182106c20f04190cae1a1832a86cf100c1b340f1880603c2036c40300d90e062078380838b103c0e24329881a0ca2288c5111269146e28889a70a3620344df46778a2219dc40189a88d671acc48a4925924a24524b1cbf117f925865f78bfc92bf2fc45fd495d97de2fea4adcbd917c925665ec8be292af2ec43574955972e2e9a4a9cb95174d25465cb8ba4929f2e545d2494d96e62e1a4a5cb75170925265a88b64928f2d4c5b349458d4e2cea2b3cab30acd250e55a856692832a2c54f493f95122a7a49eca8b154124ee52f8a729273298453a400b8016293a49bc00b149924d64d386768a2324d42888980926b25f44ca4673989a19ca355cc4b0ce51a866268c508cfb312c628409d813a28da2b0c09d1469002e04e800b1471155e2b08a1c813b24d433e86ab0d4202742ab89e4926b1584510492f8ac2287a339cc4f0ce520de6208836922b30bc48a492d985624ba359cc090d65249660386b28d633014358491998061ac2357cbbd0d5d1aa65dd86a891772ee445d8919178522ee45d8bcc923f2d0c48ec56916591a9e57f86a68d072bf4341468195f61a0248dcaf70cf115a6003891b123a2bd42b48b04923b2474589491b92362c822b3cac50acd189e56186268bf32b042fc46ad957a17b2003c9170d5a001c55d89251595001e0038ad8922f2a94489ca91122329ec487ca6511f72954469ca3f0d4b28ac33fc4f1142d19de4de851a89e3203427886a50cfe27744dd867689e313c4504480d934a200e4be8990892b244424a46b5921e1252339c6b50ce6203462d46738ce6318a35ac6b51006203462c48038ce63182359c6b3183a245c60946b391a6309a358c6b11836245c60846b191a63092357c6af12322f1a357c8bb17a11aa6354891917891aa645d8bce8d4f1a9c354856916191aa648e8b1a8d4f246c59446838d061a9c2b48b0a8d4f247458c468392362c9a340c6810d0615a45844683923a2c5a340c91b164919e633c86810ad22c1a340c91d162919e648d8b228acf159c33c892515a519e60038ae08c4f1acc313892515a1189e0038ade8bf31ac42fc8925159d17e60038adc8bdb1abc2f68925159917b60038ada8ac31584354809d13c21a0a2b0c4f11419146e28d86a70d0219e44ef451b89e2282a24ac6270a3612542fc85610bda247a35fc6bf1006209235cc82107f21ae246bc1e101ba0632435c1110abd1d1e40b85b70e8d0176255805f00b90926000824890a70c84191483f902a16e448948118356036c47d80a28a3312b446b45178f0a1e1c28c851681a312b408a80e701a1172626285c8901712ac42947b38f661f1c3d342098ce208222b7c0050add0a364dc850f136d04ee05484ab00ea0a340b7813a8feb136c45384e08247074c43581d682432054090885f02450f561ea882087af0f5c4104095895e02523eac3d510410f361e688208d0b0f5c41045af8b5e205a2d8c5b1102d16762ce881485770aec40e44b980021a1225ac4b50fa912de25b87f4882f12e420b430f861e207a186c30d103d0c2e185881e897712bc25d47078e0e2072381c703103903b62aa881101d901f6253807c843f000410f47058e0a207223bc00308ed200625680d0857b0af440e42bf857e2072161c2c310390b06160881c8ad712c42b5467b89560172015c4a9005504fe09f8816878f12d41e34127824e2052316c1211029047608e88148b37048c40a4125824a2052294c4ad0a5109a6134881a8b33166440a45938b2620522cac59b102915662ca881489d712e4400427184e2206a133c26710350026004880a879f0f3c41044838956120a20fc009083d115640a856d0f7e166208fc7c507da1d9201bc03708aa205204ec67b013a27044db850f1371))) (q (ReplayFast.packedGroup 6 0x1f5255ec81702322af2420c815024e21040924ad58ba2128c4d74ad3821a043c23d4ad18a721ee43b2424f849e206a567c0f708fd2b360c3807b03192b2e53b892b15022a5a539c81508a229ca564c919138f2a244e3451d97f224620d5c1ab0a392b1e14883eb07b12b165468a8f125218844164851953a214453b8a80958725b43c04881903609b4440826a9583280c4f48480957f2a245ef4abd875e156a4c5c98b10012aee247848085b30b6c44082d8908f2074161884705792ad633385fa956708c411788b78f0622dc3be4aad8c9a124c26c48b38ece22cc3b64aa98e7e25b4553c00305ea11fa552c69f09712a863c683c6953f07ac0c34a398f6e28e2220c6970f6e1b644d4844109012a5641081790ead057e3a48751103a0a24187415b947628f40ad815f08fd23f628388fc915313fc45485028183061c060818a9527205429c87b90ab1226e41083e711350116022881a94f3130c26e402f902a0374017810f015d28361f48a0c94b31a3408f4a17896212024e1c7450e9e20b2384c81d0e121c0a3e6c7cd17da258c53c89c28d6b1f3452c8bd316c62dc45ae8a168aaf1ad45148817102a28544fd8557146229124e4c7cd14b22f4c4e449578f9a270a497ca5912ad22ee52c88ba8d5b1ad449746a593ca1ab2340c9e50d01125635a84950d4a2ab2341c9e50d0525164f289448ac31ad42b04a918d6a155a230c4950d6a118204ec6b50139001e24a86b513ca001a41dc6b5092a20ea351c6b5092a1a8a2b4c4950d6a27942b48b6c8cf3125435a86788ebb1ad424a875c9507125435a86a5154d13c635a849509e112ce35a8495096519de35a84950ced084635a8495042119fe35a84950cfe2a0a49dc00b127524e60058938924b1f3449246b38f9a1aca358c7cd0d6124663e6891892b72f4c4ad495997a62562354ca590d511abe52c8bb30d5d2a2e5e98bd495132f4c5eb4a7f898a131c23e40e981d220024dcc64d1371012605780490249045e08a811708f512fe25f858308851ed63d787b5105926de0d4845911fd20fe40a883f089616e44db491d8bb2176c40b86650aa2247423e857b042e148a4dcc6690b02191a2cec8150b3a26de459859692f72a340df8a8e85df0bbc17b882a90bb207c18e885c907b20841fe883c8fa31f4440f450f9372143c4db497992f2130c4bd49ff903a2de417589fe94fb046453dc1f903b129e64768bf894e7195c2ac4279892a1ad425988dd09e216cc514427784ee09e441542278d6e089c1384a699682206c5b08b6314cf09f45a48a6596562cca530cb5d16be09f4595891094af20dc496889714ad23062fe88c10bf5144633385db0a21295605381e30245276e3db87aa926f08c447a400b8d6a24dc4ed8a2713b2295400549db8ac2002a4ecc9fb14251ad64ec80df13b5125624a84530d6929665db87511769295e629867294ab155c04e49a5934a2072402c8f31009293e2d98a14949b1cfc37f488390420fe444148e796822d2204cc09911cd290e343869b0971287650e8780948308bc19882de9397272c40b42e588fa153c1724a3f8a02086c27d4a39890225cc34984490db128de284844d134e229645284da946b142c286882c8f631b743d886d8914f141c24c85048e13229c3844a338a0e12642804a2f893e202a516c65708a2208a515c1ff10e1204e40a87c50a72204a512c50b0ca6138221dc6d308761b42511c45308a200ac08788148cb7196c32b81d5020a2052115c22b043d2886017802a943f129427e4a1d88721dea50dc81f049628661988304942f2dbc4e4cb8317222722508c4a50c0d283e13f847e941b0fec1ec49cf83f2273a505c5b709011a2634484b89413127c2724a0797d22fda502ca3b02b228f2501ca8d0c362a3a500c5b3145217b24ffcb7d0a372e345ce4511893e17ea108c5110422146a4fecb331691171651d85c5147927ee51d814d147927e65cc82fb173527de40b85470f0210942d849e393c6205a4f0c8170a4615444f049f59476170c51e49f393c216a24f8ca6314d5108e40b85450c06108c2d849ef869a12024f6c0dd030d27ae1f483d893d32a3430f8a8e91d72e644758b9a86930dd41a48704882b180420a85fa87871c241e1851e93cf0934123847a82df05b40b7847a93cb2bc434c8af293c715443e5852313c308742d849c992aa245c4ab8bad12b21aa44e449d78c12275a3b1c5370f161d8a4efc60b13092776294847c93af183c41649d59702274e5c88ba093a32e845d649cf82320742016c041005927362ac82370b29272e3e58522939325745eb89c3138f2f7c4e2cbeb17f10bf617e847e9387249448c8837125a19f444b86aa91cf079c47349c18c1a12024dfc60d097526f6100882a93770934123855c936b207c1858887060d26ce5358a809363122c241449d8c1a127430049af890e120a434c81f014e0c74185444f8eca10843b641d783a221a40eb42c9889e1b4c1648596935b151430586028833109c20c86029357141445584fe93531edc34b82398da208e436c49a7889a142426f49a58eb21204348870693431edc191499f8a0e126c280499d904205c44cdc3eb079d26661ca8624932f207434b87e30a3d265622887c50da1264e3a484511323124c32b84d88abf15b42c2855f102926362a884a50fda17ea4c5c5550ef5) (q (ReplayFast.packedGroup 6 0x27642784bd9836e20aa469c8d30bf10dc63e087a486770fb41b886970ed9038619d841e81a703840698800927330ec3f78c3c85c7294452e893882a32a1c428414f829e05441714bd789ba2284270429589ee0a5446586d6837706fc0dd847e97ab207c12784cd104a0cc440d4bd387f21fbc5894bd182e224f2085c5850216205a529c81d0d222eda528ca5102e6294a5e7c82107ce0a441e7489b90420a741fe867691272084148889a8dbf2d5436f8b568cef208444983cc813725e44ad809b131e19da04dc81f0642026a5e6c28910912f2e55f8bea91a31efc4684bc98b0224c25e3c7890ed922de47d86a491671e244594435886a112445b41fb83f602c40eb4bc587d20632231c43708c622da04dc81f066e026c1864bc3920220925e0c81b075e092c1334bbf8ea20c3a5dec9791346143c2594bbb92f219da5a9ca6d15022d4a445c3fd11152ee65788b4c976f20743a484930dfd2ed635d86bd08f92ece033818697631edc3b64baf853a20f2449c89307a50abe15782de8bab174c2ea847c975b15443e58a1c97570d4c49e4ba78d6e06d413b46778a1e19da5d2c7cb0f4d03464b380d08d931b1c36484d8973f161c29448c98efe23243c04b9781be03743b2498d8cda263227cc1e102e213e2587c315161d285e17a8739142d2e562fc8a9715552c96061847e90ab05c442a49e583f6189e0b181d881070aec04182c28bf327942fc456793ca21ec54385671536251455789490c4e233c578894f169a24bc5b0895d16e22c944ab46a593ca1a925c7c9e50c4d250e4f28942971727942b3400793ca001a2b4c9e50ad12e1e29b88fc942f285c23f496397ce1a9c5f5896312ae23b45fc4b8583f207425bdc3dd07c62cba5bac66d0aa212644604b73899610fc213848080b30b7c02c82d696db0104511457583c215d24e3c74908a213624a5cb33169e2dac4a38b7112962e044a78b91125e2e844ae8afd138e255a5b5cb4f14d105be06e81e102de01840c34b6982ee0a9403a805c96cf1cb45c449f19536214449589f096cb207c14e868496b70fa41fc829d02e20f625acc66515be11f42a586048b9728ec2e58a3c96a7236c54b46f987ca105a37bc6f90dee1d92303c66d0aa2181a5a8cb5516ae02ec507475b8eb620725a5c44508f92c4600284808eb72aec3ad4729903a1ca45884b4792da1a743c14b45823620ba5a1c5850ada21540f08814967b2d544798b568fe719c433287f29677153c2944ab98ac613bc2728815102e07840914ab78766206a524c941113e25d22ffc7e70c1e17fa4f2cab903de2ada04ec9e5013a21bc518409d813a2922437ca3b147a28a44378a2685432dac1508b6887730ee440d4b39898e110a59bc5390d2e1d92204c81b044a0b7c07b826e86830d04204847c83d7205401b81eb024d2cc633888710ccd231641082971335132e3b388c50ed5132626484cb08f92cbe0a5814710552cb62448482965311fc0d5806300b6021402a8094964f15745748800964b2e045fc8b9117d62e8457e8abe9647207c1448331161521d650a87fb102a291452389fb144e17b20eac87503a92c2e40f823d16152c863f783f90ef52c7e40b84e50b5115d60b18574963b199c2608500963719c40fc8600963313043234915973a2e7c3968b8912292c5e3e58a0b0ada16d22cac8150b6e14d42ca4b1580ce1382589c5510f961dea2a9c5530ab50196032818685430a8440f4b118d2a1c22587c31f10552c360f180a703a52c2e18c830e9513019c26f4a4b902e19b42914941891e141c26f415797ee1ac20a8c15102ae0582425ca8d03762a3a160c81d0582212c161485583a621540ec493d90420fa456b487b928224f45468a8f150a21ec53b497791ee0f321e0c4db0782136223ac1e303b705c40ed446b88ea11aa4adc9a312f208424acc32312da0fb445a87e30ed2175c34c848112ee0b0a357c6af12b51a0635789588bf317e434045618ac229224f2c09d1495256e544895a8d4f2a245f046838d0627943538b3c95ff1a0c59c4af18d062cda354cbaf0d51197e0598af087731f2c1dc8816876b0ed440d41ef83de197c40a49b9898226e24dbc74915fd23860d389b68cb7193432d455f8b02157a25fc4c10cc2142c27f448b8baa122c48f43518d7a12fa172c1a305c908b61a8829b045a2382584c3ed07a51fee35687fa960f0a245204b059122145c32984dc96071efc21d439d903e02c44da439b873a0e6c4154b01904223dc1e74aff89261a5c3f1870a95fb2eb43544afb808200aa57cc1e503ba20aa57bc47d09ca152c2e78aee95eb02d42ae4af388a21b42578c0b508f52bbe2998528897f116c25f4aed8f121a743be480b943a120225cc6e70d3e12e23f0c489101513ae3f084ea95d727844fb848095d30d541ab847a95cf02cc33d42e5833e065c2e782e495cb02a4056847a95c71a5c4ca492f925e256222ec28115ba20aa02bc4b309e223744fd8a26808b011422e881680ab015402b818a95172e7445dca8b175622ea042c083010e062a02dc05b010a062a570c4dd113e137a505c5b914152b7e2ed85d908f91f763ee84ea93a327443544add96aa2b745ab44b98d1e12e2140cb5716aa0a0440d428585020a144154add850a206a56dc82b0756052c3e946c38d862d5a56cc6cd16552b5e41083cf111e) (ReplayFast.packedGroup 6 0x20540f08ba917fe206c5a0833111620c3c05880b50166268c287805714da2f9455585f915fe2d344a38a6916e225346218b6f139131164f0880a93932f9c5c48c290b6e2f6c47689c898872a8c4c78bbb10ea296c2878a15102a268c02b8a6d17ca2aac2fc8b411036289c40b83b914c21a941df8a3b041207640858ad31496087c065804504de095c5958b3316922d745ab86df04fe082a104c18507720822063c18501fe031c5874c41902a07840828840987f206c112827504dd23ee076800515810efe53b898f134630e42878a5f11f624ac531420b947628f40ad84af04150eee50a8a91013a29745dd887514b629c40a88aaf171e2bc45a682e310f62e2c4a28949119e2e2440a85670d6a27e417a8b4902b62ccc33f8b94841b29b45f2420981fe031c1dd8209041a0efa017c81503c200ba211c423102d2f9653b8acb15022f92039c2df05b608940394c3d955617e261dc8dd14da2a0261cc98f1346143c41d421f8452087a49cc64d12711be61f883df07a507b60f686f893d72ba44f5475d8eba1a92405c9f7101527164ae8abf138a255a61bc36706c522160f08171110928ae0588a2a986b1134369492d83c221522dbc82115d224f22ccc5b70a6a166248acb7f171a24544968b9c9867153c577489f8d2e1edc44f4c318a56150c5cf4c2f8fc62682616c29d0642029c1884c2b840e11f2613c00712261b7c560448b8942122a612c6970f6e1f8c3b244b9976a12e423e4007800e15a4489898184fa2caa44fc5370edd216648889128d171a2c552483f82e22c321c4c5cf0ba211f2062c821018a130c1c4881f11620cc440d402b808a00aa344c44b0a121fd22d6c69b0d1114a624485628a2b152c29443c5902a11443df88588717145440b848108b216b2062c749078a07bc1c580c5102a193c410817103b219c440f8b0d113e0e1c1dc894115ae24f41f687b9175a20fc40b856d0aa2282c2d8483f875e206a3abc0b112f1165614e8756878b20840b8881f1042031440a838715ae24f414e83ed13020f343dc87ef175a0f141d7881a878b205c2b685510b2a20fc240881b091e207c14e8a1b17ae0f141a5866d0bf9308e0fa81dd03b1308647e87f4983f1a5c37f4c0f8bb6303a293c8150f1614d446484130a4d0316062881e983b12044b6841b118d27be51389ef102d306e11a84dc982f15f42a58aee92d720841fc896b182315741e64c0f89462cb2442c1ff1109095612a8120818b208414e838910360314198882493df19e460b49978926265a48fc4530c7b1d2434b86d0818b031414e88208b871224250891e8b5727e423f82f597320bd45cd438382ea3042062c0c5070e0e0c1c4838b07722084292837d181e205c2d58c0f102e0e1c292837d018a0ee42c089810fde154433689e1084516ae05980b503c205c431e867113021fbc5898551046228743c086030bf6087c3c5834d08f6120406a89e308b215b42d585c30249108e2118521143a27bc2fd4c1791ba293c02b4a619682206c59a8b4914c130563aa8008981f0ebc40d4be9972e30244154a57895e25920abcbf917d2055c52b4aa797322e6c4fc8aa711d528be2448a2e975b1a545e348c38e521d6a2e0c48f14990926347851e841717042e1848081e31a3c38440c582e60e1c06283ed15ad03161058817070e2084062890101e205cc1e683470fde2c4c5d682310e3a10c42f583430dde1bb2105c3af103503c60b983cd07f22082062c821053a0312076ca8d03762a3a062c173070e0f340b58c0f0926305c60a80670716206c0628173070e0f34607848f182e305440b83b90b02230a062c63d016207844c082490cbe0354400818f018a02f410480ed01e2082a60cc8fd11c21164575c8ab0a09230e40b87ef11862eb45754c15904205cc1c3829d1829305e1d7881a982b20841fc83cc98271edc34b89a70eca0c8c2ef8986981f1d246074c1181aa2002607c38702e6266c34b851e981b0a74292499b90420a444cd4c0b895e12024c5c0010d3e262c32f4c0595c2137c22980ae97df301423e4a83893e218a53ac9a912d9077e0ef81f503b129462e88a2e925b0bac5bb4897925a225a4bccbef103d252e14e8a1a9273124c4c98c07015d0a8615089391295258e49c896280af29444bc80568acf0a8449c85668f9b24e43e646b5854224e435a427994a225e413c49c9927227224abc93912ad244e1508912892b25e45288494929b0a844a648cf8542233a230c97908c1001e4bc8a51000d20ee4bc8a5110751a8e4bc8a510d4519e64bc86788ebb25e4528875c94bf25e45288a8289e325e452884f0896725e4259421192f2084246eca5111b919fe52889790cfd24ee528893a801729440058a5f14e920de49c8836912f24e444b4b6f85422dba52eca5114b9296e5288a5a96e30a845b8432d903e2c3c415832d061d30260f481470249301e3a4845309b1265e3a48996980b153c3bd4c03889a287424043db90420f6c1f8868490ef20843428877079d300626088fd09c52ff619b80b11049109e2a3842711912fee2a3878b1191270630589c097ef035c4004bf18fda2c4a055c0ab10492fbe19988b08ad329441508979168215a252bc9390d66295a5f6c8db14ed101e20387648ecf037c3b34be595322f8e531880c97c31ee42bb87a497bf29444bc867911ba)))) (q (q (ReplayFast.packedGroup 6 0x296a5afcb5f16dd31563db8587176a041a629c23d006d314614e8162989f2ccc55b4c4d92562a5a431c81f05120c3618c830c882f23f448484de87c311642824075867a01d21cfc863090107c61cf83e1064a07c420b4c4b902e16043328551084531264b78c1393be12021d2c077074926de19889bb11610bde3a48a370926304c4db867105ed311e3f78c4285ef0bdc0ec4c4390420a7433b4c3789622d42619ca3517ad304e3a48a37092630bc3f18c1312dd26de61783ff136d30b63db8ba49837218409380df0ec925c656981d282fb263c50a88151346143c02b417b92e2231a049c821053a226c0bd817d0125303641081790ced300e3538bea97a30cc411e8c2c82c7058c40f4bc595d22f3a5aec18102fe15745748b5c96cb173c6194b5d887a087a587cc1b09b10826097820892b7205c51489fb0d4502664ad8bbb0132263a567ca15102a205c51489fb01f52ade5a4817490af02ec42b4a4580ee00dc40d4a2f841a236c54b4a19862e2cbc43043d587da0f52205c7b7104205c435c87a7103e206c03b83310815217e5e88820804b009442f881f13e720841fc8c0c90bf0ddc012485797122d545ab86df04fe1b9410588dd041a2aac2fc870105411eae5148139144d144e0b8835d06b607a2205c35d06b60ea632f88b0874f2abc5c743a590ae22c217dcbf30f1a2fd2131c2fb04c507b618f81ec870303745e2437f956e205a1b3c04b159d0d8e5228a5a854b27d45604075854a01d2195c3bf0d4903a606a80e8849f103451e41e98cbe074a0bacb5d16dd0096012882082d7144c4b640fb8bda2372012c0fb0772009403b8364823b01dc07f40259036009407fc81f053a00da07dc815004a0ee407d807701fe042c3db87a681ff20fc40f40fb9036205407d810f021a10f401b40fb907e207a01bca19103d00d601b80350da101de127881e804b208407d807701fe00941f48b6500ee207c40d80fb01fe009414e8357023a279c0bb8676823b207c03b80ff004a0d541ab881b0662197c458407580ea0b5a07dc07701f603fa083c7a7117e1eaa07dc81f077205ac40d884302e900964108815020a041c0f4881b0756210c1dc881f053a149440d83310f6e1d2440a811d117e1e9c12786bb0d7a22c4204830f15be28bc0f08bb5095a2cec06f80250a4a206c0b383a507520e9c195836710be0d8c193822901f609ba012c04911f202bc23f80250072016401d8229186d0d963db89db117e1e9a17bc1ef17ad07a61dc881f1036210c083817587fa1fbc40d83310d2e1edc3a48667023a22fc3d3824f0d761af456f8a2f176a2fbc2a78b3b046228742fd852d04de126424086e518061b3a08ec9db12461aec35e84ef15be28ba083c81f053a206c1db83ab10860cc434b823d187e0c3c18f8257062a097c12e826f045205ac40f829d0f6e20540838525028a2cbc4b283df0df20bdc0de817508160d8c3c6836507020dfa083c1210206041c23d81770df22c241968b9703d204720b5c81f053a1edc40a83b902d60fc440d833110860eac11e830f063e095c18a8b0f04de2cbc0f4823104520a7c590810b0206041c2a787a708f612ac5da456b8a921e2c29b860b0ad5217e1f5817107a506260c4885f031518a640a865f01aa3102210c8dd14d90f0e4d1850f0cfd03fe41080ff00ee205c2c0881f07720a740b483fd0e9224c43fb87f91612212444d87b70d2e1e9c3b28bc70a3e0f0c3b68bd5084212042448517089a2ed43fa854d0c5227ca60ec8dd10192f961448aa982c201ca515c91d0f4503fe1dc80ff00ed285e198881a9393083454b88dd12f6056a380cb99173627e413140ff903e208414e80fe82c70ccc05887d081ff20840b888170cca16042a885b113c21d245e4863f08461fbc33b8b0907a60fac3db869707862eb460e4077902a078403b810501fe058c0fc81d8853f097c12e862c81ff207c03b8ba910422854548809d05c629744c78bbb10ea296c538887b15462e2c53b8a8513e22abc5c78683102a0414515850f1346015c5368be5155617e457f8b41169a251c5348b71129a27ec0f08bff02e207640918139016a02cc51483bf0d4a29845b789c8814725ec5a840779042207c40d8331102a03fc087810d053e310c0b181e107fa01dc56989e713d608a418782df00b225fc15887b70d2e265c380876d0e12019c0518aa893cb2cd45a442638e7e285a03bc3fd103e0cc405980771162098c16b40ff81fe20821ddcb5d16de2df21a4c489176909fe5aa827f16ad07ce5308b6e81ff263c40a81e1188627944d1850f13de289c07f41d58a0e0d2428241858d2e2ec207fc8ed131e2eec43a8a5b14da143c5f38b411036207c1fe829d102a07840ea80b302c602d44f5897f17b607640f9818513ca268c46d8aa317522ffc614883d10921be41f28b7708ba0eec59587b70d2e08f41968b9701fe2102621c8210772310c40a8c4702161edc3d34c47903e05c450a8a91013a0b8c52e898f177621d452d8a7110f62a8c5c58a77150a27c45578b8f0d06289c40a81e117522ffc49681d903a6268c10480b50166143c51d89ef077e29b45f286a5155617e457f8b3516d62d3c5b88947129a29845b789c89887208440f8171053a093c50a8a91013a0b8c52e898f177621d452d8a7110f62a8c5c58a77150a27c45578b8f0d06) (q (ReplayFast.packedGroup 6 0xee4083881f02e2225440a81e10c72191431f8633117e0ee440d83b306f601dc07f437b902e1aec34b8749164e2ed42a58b9f163e16c406f852d043a1d64384837b0e0d0e0e3a4844715590dee1f68bb283d305c4003881f102a0ee40f4837b016a02cc4b38b8086ff1af435d8af706fd0dee0f087b703a6042c3d341e98d2e01dc40d83a5016a02cc4b3822b0cbe2b4c256838306f62b1c0f44895933622544e4437d86fa0ddc1e64b8b912a0f3a4b8c2110bd90aa65b08a5c854f0a9c154865f12e12e0614e8b808ceb1e4c33a4a2f987a23745b449c9852220d2152ca2f13922a5c46e800505492e0e6278b7c94f7041453d451f800e205428f881b03c205c440f86970f6e0ecc40b8b83021615f4289899b03d224125c1c3b91245147e1dc89230b02205c1d9881a87ab19c40ec41e982e21d2403b8bb5045612240f4851f06f60f524abcc2915622544497895d12ae2fe45f58abf15fa2e845c98b7d053a21245bb45418bb214b42a08b9e97030fe41e647ab944e1eac5b8c10518b92216082888496df2cac5a94b3b944e205c50a881502ea2d4c36f827f16752da65318a6b100628ba5adcb9317412d4e4878b5f1682244259dc20b0d4622da352ca630d4622dc5f686a483672e9c0d98276964f131460741c1951a2a3c0e08bd8849f093c51d40e9821a03a23c6cbf30f1a2fd2586c81f066222c20f4c1e1070607a2115c2a7045512ee2408759097526de00b8013164d0e961d2881e82df26dc40f40d182fe004c0684015802a00340b7415f82be207a2e9c5d31861250e0b88b0c8d07250c3414ad597161a0a4a2c943128920de5c589448d4320dc350467d906e19f24a6cb7112992ac65b88b8294bb2dc45c045618ac2297204ec09d14b9296e5588b8e948f291c52d40938126208255acbc5104125de4bb88208fbb1f7440f43418682207a0b2cc53103d03a60b280e88df31be441045998b322052557cc0910290cee3e0833a9117222c4104a51869e2d6a275c65909d50e8e628881e83db0e8c0f64a2b8b9e305a4cbc48714a10a564cb881c846b08d414a4097812e2da228cc5d90a9e146222fc04508bd14f606f853c8bd708c42f54915922a27fa2e1cb530419001e1dc8007104228ac2e14093903e0a7401b824d01252aae22c84fe94c3153c3b04a5f86ca2d945da4a2b903604741b248cb81be090a049c24701251f76148831d1369170e00385c3099a0ee4410881f074a0d922e1c3b9000e170c1b24761894a2ad22e1c0070d761af456f83b9004a001c3ee87f9117e1fdc2e18761000e18cc3ee476191961af435d847d14562cec2a7876111911c1e3648706945728ac28b898b089a1fd2508c7ed0a9e2842515c8c9080a231a4e8c543090225b42eb84051191150e3c58543119126c61f483ce9317145c4b6848f17ad1f76003802507720d9435d892309de18ec2e144a3894626c23a6c74d0fb917e661485f88aeb04142ba46a594be1a92489c549119121d65a68b6090c31944324889089d71d3427542558cca1734323425384a6095241fca9711a51b5e5c989d0861b207c148830c8bf32e4c5d08afd0d5e226c58545dd8e861ed224ac0df030d0efe0d48c1886830a442ee42f7892a17e2171c8170b0219944f18c4b0c7e28aa003c821102a001c1a08105107e207a121c7b70d2e1d92003c8150682041400381f90c4d001e003882081471b5c46586ce800f207c01288150682041455183b903c224b462e81710ce21eac097813303a602cc05a84c3000e205408281e102e2074c26180b50166129462e812f0ce21fb43a483b905ee124c4608ad518be03744308ae90a9e1524092845313162ed420b87c10875001e00384c3102a07840828629053e3184153824318cd001e595872d142a2a4404e82e314ba263c5dd887514b629c443d8b8b14ee2a144f88aaf171e1a0c0be820d155617e457f881513f60efc3528b35169e251c5b58b71129a29845b78b8312a22ea4531850f134605c40f0881b168224440518067000e2dfc5c98ba115fa1abc3ea8c6881472d0440d8ba914c6143c0b888150e92263c08289fb142a269c6138b7f17262e8457e86af18d203741f48ae910021e4c1e74007800e244c42580a298d32ffc6148b0a984f29dc6134c67867e0c3a632c3e918c72ba41e7462783c2189a630c4a50fda28cc2808a3f12da23243c185490d3a23f262fc815020a317406e812f188131760f0817103b12bae24d84ba93db23f457588fe8fab0fa44f64381929e2e444978ba103af2bf4585419383c220840bc83e90702075c4108179016602d457487d503260f3c0ec810d0f252c2e5f38bdb11da27123ddcbb50d1611f225cc7490f7612e20ebc1d703a6064c086810f0f2630324c6c72b0e0d1c3e46e880289731964275442785222c2a1a0c025102a0ee440f8821053a205c1a080b10d7e24b40858c2c8683208414e835106820ff40bc889b07a60fb43db8bfb175a23f421387130e1a1c3c43c854d097a12e2213c82102f21a5c14e83fd07a60fb45e6870886830d444c687ed0aa23174589866d094a28743918a1f0bfa11642138481133e130c1a083a5185907ee0bc81fa98bb1fb434f8b128e231c94391877a8e1f1c3c388877a98b701dc1874c598fda12943368551118127565b889d515f9146e28d86a88aaf155c52d4c5790ea) (ReplayFast.packedGroup 6 0x1fec1b18a77152202745388a8513e2002c43d8aa3074e1a0c40f8105000e04cc0f087ab18ba05c449689430ce2048c0be82e3098603142e18c3d15fe2cd45b58b4f128e25341a386e70dd21fb4630871517de1dec3c1821506890d1e5ff8bdb17522e245178ab11722255448b892f15fa30a458543458a921e244f643439036207c1988815020a08f4314830f0452094c1374133903e208400382ab102a026c08281e118ba05c406e8133024602d405989b715d2197c123881a85c7263c4d18c390a1e0ac645b892b0d49001e0628006854b20841a783f907a10986352883b125622da104c81503c226ea04dc817075a1f3c04d82090b021d6c06288170cca148c1a3863f05c61e8c2fb85f50866085c5ac42098eb60eb440b82090e3a2fc2104c8170eb60eb404d80c502e60d1c40f87cf041209840d1890684c3205c3ad83ad013603140b98347103e1f3c10488211202154437686ef0686098420342099042240440a81e10f9e1614272892d18ba074c0008433086210b4104865f0d56022c0928841024e1f0422987490da109863f78b21143a17aa0b2c6970da1058e0e6816e81371d6c1d68261018a205c3e786650b02208448089e3103e0ef44288b890562207c13088170b020eb43e7875b0cca0ef44288815018a2ffc41089011852272c02289e3142a2a445138a31103608f404d85ed02c6240440f88170b02285c11e830f0bc205943e884cd0fd61f9c2a886650b621f8c3268933016a191c05284290a1a2d743fb87b5175a2b4a0b1ca63054a289c40f823d14ee285c1878165131e2c8c5bb87d10fde2e2440b85510cca16c45d48163039e02d44d1817d16ba0d140fe8ac6868b20544b6877f04620164137840d04a50ac615883650f6e2f241a2881b00ee29141d287f70d2e1fbc3f580b5039a18cc5ae8b0908450ac640f88170b02285c3328bff0aa216c45d48a151522289c5188a77013a002c40a8b2b120e0d945e48a5f173e2d0403b8a4517aa298c20d830f131e29bc3a58bbb150a21ec2f681a3032e0ac43198b3d0d860f02211c98b0ed90ef62a887ed077a1c6c3bd42b1904205c440b85510cca15ec2d889e11852108c4ee87ef083620d433b88eb16ee147c2018a6284c31d6c4108261102e0eb43e780c5102e19b45518b41103e285c40b8c2917fe2ea40b889010aa22f9c50a8a91144e28c44f085b110a21fb43f78c4717120ac441a8b0917b6268c5bb824311da30b43db8211083601dc52283a5175a17b4240830f11fa2b04523896f091e1d2c261854b09bd214640b855113c2160e2fd8c170c050ac63ab80771859091e123821e84c3205c1d687cf0eb620542c2882112020314130816314121fbc62e81e102e2082433b83d310820fb406f824284c3208440b80c50b061d6c2be881f0dc22e245d48c2917fe24042c28aa3075a1f3c2a88be7142a2a445138a3114ee02740058815165631740f0817110aa250c338820903a6263c0be8a3b016a02cc5de83630b6e29c453685c317b62a1443d885114b630f4476883715e22ccc5b58b4f128e253440d833116822d2435a8b5510ae09845bb830f056220d25aecb5d188d28263368551123628242fd4c17869a10624ddc0dd0249102e4f483b592f6093a1d6c40b10361d6c4108817075a16041da87b7103e26ec1ae835b0f4e197c1d249bb9376207a607cb51095e2cf2604c81f17023024586440782e619dc1e983ed0d2e1edc203890698130d7432f440b902e0ed441080c5103e20544f98bf506ba043c2c2840a93770cc45c0822b02fe26ec32f8bc297eb07842894af587f2310c57a816e8eb707a441042a594c629dc52389b305491a86350875a956f206c5a0827d156d12ee24784ba920f2ed4483422b848e08aa350c6910e1110663c08a1d08321202339c6a10ce51b5e5be86d6894719942e684a297e71c2c4b64bd9898607bc5eb44f986c20d7c27c41e9818a07a227cc65f09f11d5e3ab881e877f069c1df46a9973a1aa25e2c28b13392e9e47e8bd68f871f0c3c2876c8c4f07e43134b8f922a1aa258fcaff1699151661b8b3c8947151430584a295a7205c2a889e106f61f9c405457f902e19942bf845b0a4527762bd89dc93ab2cf4553851e8fe31fc44e442b185622752565c96d0f012636247898c86f7205c2a889e10b620dec2404ac783ee27a409e8ac68e17123c395870a958f2f6c50a8a91013a28c45dd85ed148e29c45358a8710a2002c43d8a5b0d062d0440a880d11a62bfc5a6894714d2233c52e8b9112aa24bc5858afd1742245c4fc82f5145e056c3ae49d58fde27545904381956225341c041d7925e075a2a5cad90d86152a517cb4110362cd45a98b49165609f40ba49d5846217ec25382dc89ef113427b84de935b11f42998764915b0fb456b483582e214b2383c68f154917c62e689c10be11aae29287ef0aa21dea33ec3ed079d16fe2a88a1c8b7b19f43554567925e245c0eb454b942a2a4404e8a6314de29ac5438851074e2bc45a6800b10f625144a488cf102a1ad42b38b4913f20bd4599815b145d14b614588348a3f29dc5ed8a4714d627c45408945054a252452d88cf15e2253c5a6892f16c2275458544a38c0a22b44d6437f959630f21bdc5bd0b7e20b20f4c51f03d2001c3db83b9004a18fc322837b09460dfc083437b8a3e07a400387b7004a))) (q (q (ReplayFast.packedGroup 6 0x14be40a85630f7e14ba504c31b06262cba502c69905750bf65cd89f905f9280e38a871b0a05055e5ee8156940307f40d487cb168d055e5f388ed02ad10ee23e8bb51212111c21d88fd09b527c601e87d293bb205432b8a928a5f14bc53946d591421b524ebc6bd09de2ce21b3c81d07d60a4415d4033828200cc2ad42e98c9a136c26e844d091a25b2161c06305d20afa157c2af18ad020e04183670585275611882669397208414e8c0c9387275c2e68926937b0bac5d049bb834a069c47948f590360cfc47a884304dd26de3fa84e109b6019c3a882ba935b2ff440f49438f6e2412496c3630b66315a472c9c30da503ee5138817102a284c2d980fa80cb078c1f5817100c923760b883eb018122e63f783cc91131a345524857903e029c3ee484d989a2da23bfc77f187920ee1e08a0a8fcf012c47247cf81be14e409247bb8cce2302378c54d13b9159637886db0ac9173e0f781e709b11456031808505890c462e78514860f205c0828306855f1ab440b8a2914620c42043ca6b150e27c203dc08700f60af2156c2ad055d1eae03b830880a7130c412405180a2014c41247858662016611780588eff2eec3568a3106c629b433f8c4d05ed0e065ed8380879f20841f4834f079d1c2e3a4870a8eb728d458e471d889a1b3a379c1a9089a3002376c05f0dd917263a485c8892f125c241467b903609a4444826e82b7003414b80610cf5054e51d8a3d02b620542d98817140a054a050c0a1103d0bde5dd86ad14620d8c2f688dd16d2298c35182f717da234a378c9d70dba1592377c74908a2135a376c0dd153d1b9622885968d870a1c50746ab8dc21eea14dc6951165091e14d82468ccb1ee429a427b919e253a13ac5310ec906ce13a827b03650c1e59781408143028418345358a6a1e2c46345f1840a147a0dcc1f5137906ce0dc81b2892312442f845678ace207a323c175145e09fc05d80ed116d170e22885c28acf159c41045eb8e922b8a2b3c56706c2092c1af865f161915ee3f185ea8acf092c198829d14362c3418784cd0ea2193c3448a49053a15ec2b383ed0f7217da308cadf0ec117de4b6876b175a21322fac64f184117ae3e28b368bc3193c58c426b82320e420a9c15308fd06f601e826a837306f40dc847e8b8714c42ac4311862227641b140ab8156207a02ec17700b915ee1f483530acf05c41e7454b8a6a1e2c3b4453b819e03d4136452387ea20aa0b5c7850f0e05aa28fc3f501c1131e022804309f5108e3f189ac881b033c07a88f487a30e6431243118ff60d8c5008a468383199c29d4167819e03d413440ab866e02aa09ac4510f7e2ed436840fd86620c4204dca9714b5026630d8b11037500963c188b90efd001e1dc80990136009407e80070dd21b9c20640ff8fda2982003c0070766206a07ec3b9018a04d43e0810701310096062813510420ee404c881501362e24012881b07a203f41dc809910420314012890110360f441d2881f02c602cc05a8c6481fb207c442881513f6285403b87c1076603fc4c78bbb0ff60d8c53b8a91013a29c454289f1001621ec480881f06620c3c3a8816717aa2ea44768bdb17ce0edc07e8bff134605f45de850f0b86296c34181c10cce17343268493126625bc3f18509175a108a0e0ca6304ba2cac34b8af118522d045a68947098e29dc4068a1517761fec1b185c31752234c42581c10a3e0cbc5bb44c79666144c5348b4916ee253437886f30d6a2ec44d386c3128225b2211c42309010f4606281350f820ee40838098868b1e2c20e88c686871fb43338c610e2a2fbc3bd8783042e0d1209ac3b9013204d41a186e7018a1ba4277809b0e3e1c7440d83b317de065c48343439682026c40d83b311da207c1db83ab10860314410813512022e241e88bff0772026434b87b706ca01dc2198bd50d7a0e9456f83431656131a289cb4d128e233c5998b490d6a144c1508b5516ae12c437288ea898f20544fd8a15131e2eec3fd836314ee2a4404e8a71150a27c4005887b128a2ea44808331061e30a45f38105110a058c0f080b3016a23e44d1817d177a1be42db86670a1e170c5ed8a5b15e2131c40a86f1065e0c6c5f444c796ee131c2898a630a3f28545dd87fb06c629dc2e18a91013a002c538887b150a205440688d305ee280c4f489d51451144e5a68947119e2ccc1508b4913f22d4435a44c78e9228dc4b78c2e86870cc403b830f074a2f543a4881503da30fc3668315155a20540f0881502c60d0c0a38b2f12ca0bbc1f883df00aa0b62214c6330c621e8a211c1a70a6e17c2206c7ed0d7a2ed456f8a60880f113428484da8707131c1c143d1904203141dc8099103604741b243bd8c22129c493413583d22082099c54f0f0104be22684da8133026c04c83b31035026609988150136041455189fb14ee2854548809d0016208404c87fb06c629c4542887b13e20e9c34181e102e2207c5d4892d128607643d581d302fa0b8c33884c3016a02cc2e18c3d15fe2cd45b58b4f128e253400380c512022ffc1de8821102a026c0828007120207840b881d303b204bc09a8342877b2cac5a98c29156231943db87a708661af41de86e90fda318438a8bee877b2f6c5c48b9112aa159a1d6c8cd176d0d1e5b0894c8267205404d8105103e208409981e10a2627ca099c815013627ec50a88210132) (ReplayFast.packedGroup 6 0x205c2c088f71261167e39385008ae31ba459644b58a1a1d4c28044978d3a120447e8213092d104e02283b90b4e156a024c413009218ec31f84b511d21752282c76d116a1da225ac413009218ec31f8505096a072c40d87cb039e0ee4022855b011e207c05989e7066227ba282c7a3042e12d60ce8194882720841b0835f0cbe207a181c5390b3d0b8634e872e84a3161c5b24049903e02d4059804911ee2082024c7b70091084e38d87150a01012626681cd0452012440f80a7042626e405980b51042259c128864d17ae121c24682bb0f4a248c5da85d315de14cc3ba85d70ed212043638406857702c40e781cb099a18dc2778c5500020ee432f80cd011e22ac2ad804509fd09462838509185e1edc13285090a0e09443ef89a084a31424283896d05761424283896d103a207c34e89a107da1f644108a3505221f1c12883d2857723f429b876b0ed21f6451a87c7020e232420986c1096909963f4866b0f923052128c7ef0f05084e40f80b3016a08a40e687f70ff220844b387b704a21e5c10985070a12145c137881d0522099434e87830fde2c244d042658a2e232447e853708261dac3b487d9146a1b0425a42138f6e094440f87f90fee18e432180b1014e193411484cd0576034449987f50e86084c132842b08fa2d9215dc7b704a21e5c40f80b3016a20844b386390c86029c3268229099a0aec3a8898714f2136c243844d13a2241a15dc81f103a0a4405980b512ce02c402484cd061e0cfc630426f8fc62eb45c388c684cb1f8c5d684930eda113c44889ed043225b43118aea84a3190c0248107174a0ee43e3881b102e207c41087f90fee18e405880a70c9a08a40e781cb099a2e045eb8067090e124c40e80cd052222ac19784ff008a27bc2ad87d305fe0cd4047865f000203242b88b7b0575033605881cf039613342808505067e01e602289ee809308a40e781cb099a01dc066838d00921f0408383b9103e02c432f808f00f218e43fb87f90f961f1c4774079871a01dc08383b913721e942ad8637008a01e438c872109f901e603b888909de12844d74049819a01dc11481cf039613340e4838d103e029c058865f0606023c02486430c721fdc3fc8365185a0ee43e388ee8093023c04584ad071a01dc5f08125102a26e440b8145015e012449c881d00f201dc2c487b70f4901e641080770c9a1edc1b2827108a6094440d87a507721f2431b855b008a099403c84a1090e13ec2828823144a1d4c28385090e9e2daa03cc47d111223643a7826f0e3201e41fe82e091df156c02288ef115614145c0c507170123be27f88ef1703142451a87d913412dae41687d90645154e1dc8552845308a4410835506ae197c40f4b5d93f60bda5accbd70c5613fa5a9c7cb17f52d1e07688d296730cc45f24a5f903608f452f45e18aee1782013c0cd004e11ea3ffc7490ffd2cde2468bd68ae320542b88a738f8a14e45394b27859212024f8c69f0ef902fe05f80b71085091e40b814913e1088e1118246964b0cc40af455988a21562575c5070e562baa590cc07024d261610c87f48eb70cc440d467b8c362612137c4a50b9a199c49389c30c1e1d4c3ad4229839a24f20b3c331061d03d611488f4819f011406780f510360cc413781670cf601dc1dc83649633124c53c4ae38942199c3f685db08292b4e5148817131e143c5ef4a57889a114c2408a5718352b1e1dc888082af22ec55f8beb02ad10f640b896910850b86145816105c10886574847b087a087e110821e913b0fe444e434d8c060d342fd4a938c0a2a4c2fe4aad8fde19da457c33110351bbe4c98657092622bc3774813902a11444094843902e0504421814294ab17146058152947705c452a478f8aee15b40898b85102d1cde3f1860f0e6e1e3c25b4a0d8fde154446049bd82fe2fda2b3c81f04962c3221fc5390f7210fa113c22708fd08fe2b3823f1029075e5ed8b9312aa26f40eb4289903a0a240bb49d788221da24d8c82117160f4a4abc7ef07f21dea46bc8150ae215620edc1e103b5227e410835913e521b62438bd68dab1b5436c452387e2148a13cc3fd00e503ee5dd80fa80af09e402b8814880326c4410437588020dd42fe477f87d205c446b44bb83fa06940fb84ba8de707bc32681d28de3255c410434388660d0a2b0c561147602745488a15142621b451e4327903a1d2c1934197832e1bc2350c81d0e921a820b4c169141913c6278877e8c8f069c37942c985922052297c64710350f46632882085871f8c44f41a3834614ba0cac19513ad05de161881c82b705dc0ad423f847e0f424e4c9c91041225644a8820906b20d4410452d8a5a20824c6c98d10392a965c08820884f109c40f468b8dce1a2a446c821111a0f324eac07713a900b6126802c8133187c04c422b86b608aa245c6e9164d0346374848a801f003c06842fd85fa2e62496c92d055d2a7e00e801902a5260e011801f02a5242e2b6890a84e31f1c4c1409189ba07bc6024029819a00a4048404784e2011c1334497890a125a433c86710292a4e0b987ef079927be133855b0196023c32f40fb93de03ea543c96d0ed12986065808f08f5297e35b8a16945f05040198b24942f206c137884304e1280e3dc85f68e5f23f4501440f8e5e1d4c207499986a6266242dc8150f7e114442d4a0f817e11fa0abcbdb02ad)) (q (ReplayFast.packedGroup 6 0x20c118881b0662099a042c4cd0162129433384b5016615c40cb81cf0396120447e89ed077e28fc10c87550fea218446483b908260334041c08f004d0156024881d0ae208a405980b511ee073426681c900a9018e11e830e80ab12bc3db87490d2e018c0d681bf094a199c245854f00aa249a031c05b00ce269c4b68769030a037c1f68acc80b7062c0c783ed119501565da863f0c761e9200ec571009207340e483eb05221fc400e801900420154566808500b6018c594808b00f60254252865f037e199c2458001019217f449385150a92153c317875106321edc21d401d816602d44b381cd0fe2073c0e5801d000a2bb407b847e803b01241f58a630ae2263c5dd86ad013a29bc058850f134611844968087016602d44b388f7127621ec0cb8229039e07340e584cd0392032c00e82fd036e1f2c40d8ad316a22da452d8683092a020c03b8027047a0c04045808f1656061c2098af100ce12144a680eb0f6e2ea45958a2916821fc414888ed0a1e2ffc5f389a317b6216c14189fb03322ea45a088ed0a1e2ffc4d18bdb08a2285417b8b33169205d437841998c7a066434c854b142a0bdc5998b4902ea1bc20ccc81b087a0b02075c8fd13da18ac5eb4083836e1f2c1dc80cb052201241f58571051e1edc05880b3016a06dc1dc80cb039a1fc447b84cd0506020c29d840d008a0702041c85b04521e2c3db81b70f960ee4065829100920fac0e681c901060614463897f01be06340cc4083816602d44b38049039a1fc414883eb0396072403d8083031a08c407581af0efa0b042aa82ff06360c4c0eb8306851f23f414782bb0c56033425240f78aaa03da15dc8fd0ae201240e684cd03922f5c4db806709aa11340c3848112ea01ea147c0b1039a13340e480c90a76103432f804501162ecc5ac428395c6199c25284150c7e18ec2ec8bb50f49075e1fb841e836f02cc05a8967039a1fc414883eb11ee08a40db878b11921e0c208823102621edc42d8769118e1a6404141b791fa15c40248229039a13340e481a117ae019c0c380df00f61bf412141a18c6218cc491413180ee0d92065c0b3016a259c02481cd0fe223dc0588571032e073c0e584cd039211fc00181a10cbe009c06581310aaa206c01e81d7036e05643c04131839213340e581cd039e01240cb8571016202cc05a896711ee1fc40d0865f0196009c0018033036e056409888c90a861534240881b1086267c02588f483af0ee43e587d30fce09b20acc04907d602c42b881cd099a07244b6815900ce123c03d8186836f18dc31c89228343000c1f584ad0116023c0c3806702621e2c4b688fd02b218ac5eb415989361e2c47e899f096a1d544308bd6826300cc001878311921a7c40d8131108605240ac88150c9e1ee42bb859d0f52149c222863f0c72125c23e41318cd22fec2d289ec80670ee43e5803281ef1a743c48a010f060ee40194083816602d44b38571099a07340e4804900f620741f5818700ce04c45eb81cb039e065c40d8acd0fe203dc47e818d010618fc31c881d0fe20fac445867a826318cc04140f7800a25942cf408384521edc40e8049039a02cc05a89670fe2072403d83eb030e019c56688f7103602c42b881cf039613345e481310772091c041847f03421a7c474868d000a0aec47e878b13ae1df2041c1c900f601240e6881d07d62b342b880b1016a02cc47b8bc904521edc3f8818700ce063440d81cf03961334123808308fe0114002819501ee20740db80450c5618bc4f6867b111620720dbcbd70c4623f4208888b0c2104c6491836518aa18dc31d863117ae188c284850712da1e0c4648411092d03de40e83eb0f4a18dc31d89ed111619ea03dc50f16f220740248a63127615c44c78bbb0d5a0274537887b032e08a40e781cb099a037c045881f175202d405980b10cbe0a3c01389a30192032c230892d010e20841f5896711ee2ffc5a0807b0c6218ac32786510c66205450a817d04ca27ec06d8b690f6e2f244918a5b0f4a28a41dc868305ee2bfc5a6894714d2233c52e8083008a26ac28b87690d961b046148b2b16ae2e0c0eb407b8ae2207c045881d016a0a3c32f80c91042133411480b1039a199c1f5800101be1edc2eb807b09de1b1c4458ae280f7012406f87fd01b608a43db81970ae2207c045881d016a0a3c05980270cbe0324065882111ee13340e687f10cce206c19783eb039201ec40e8821039a0fac445407b894a190c033836703160af417f831b00f604c450b80f708fe011c14183b9076e20ac49181b70c7e249a321c5d717ae188c47e86430f49020e133826d0fa60bfc04146c791fa27b44db8bd704322262321c63f0829188e5eb86c90a12141c54345d5902a1ee422288d68b3f28045768555108515c6053881e817f02fc0c780bd0186210a24ac81b16822d444a4448590362d045a88874832f065c40f80b50166259c4104197903e205c3e58bfb0b0201240e684cd039202d405980a7016219a41df85d50c7e18cc3fb87f9104223dc0cb88170cd21f2c5fd84a1090a23f450087f10ae22072242c4a1077e1f2c5fd8501090a128438b87f10fc22072242ca01090212145eb4197832e205c3e585810a2e23242a68906832f065c392859e832f280424081970fea22844ba4197903a0fac1b2890717ae1aec0cb80670929175605980b51042) (ReplayFast.packedGroup 6 0x7020dfc185139220720decb4110361edc5958bff0fde06fc2bb8be108a206f42f088e900ee1af43b8815f0ed60bc441941bf931e2eec356809d0a1e11844968a7115a629b40a8800b10f625143db8a29102e30a44768bdb102a28544fd867f109a296c578852d103a2ddc0c28bad0e92144c3c581bf05ed0706203896c837f23f417441bd8f7220c2064c0b1099a06da03cc81b039e072c26680b301620cc44f380791151027e064808b013d06de27f86668203040440b87cb039a20840d7829d103d06c644e8820835f20841e6855112ad0406080881e82d725b40b58aaa835b2f14410419b90422a54447888c820308a408087b70162073426686671466062c5528ad7079a0fb43f780db1336207434b8749175a23fc24082330e39065e4b684810d262ec20c7c7ef0aaa066c288418b853a2082080c101053a2082080c1c9039a073c40d818b047a0cc4187831f062a20544108ad7079a04041fa8b2f053d038e07181451085062e0538229039a13343dc845113362074456818a814b08f432787b9066222b434485f7014a0c3c14e882083170a6c29a85f482b324ac17b41578b2a2082078c69d08c610d42b740c18c9a2cda041c4490da901ee5c68afd173a055a00ec81f032e207404180c1003a073426681c9016a02cc05380b10916129403d818b103606b447e8b1d115a0564078881d035a23f419888210cce12b407f854f1422279c3c981b1061e1d4449988c30432137c033818f173d03c623e870d01e1063e06f818e82b3129447e8b1d0eaa199c25a821508ae056410b84810c66192432884bb0c3a20b43e387af0f5906b645687288317199c4f688ad0e5101ee04180b1039a00740cb881d0dd60f3445c81ab045219f43738667014e122c06081cf03961334277881b00f600740e68aa480f701ec5008b1311fa084a03dc817035a011455e86e70cce122c209807b06861c54276842903162fba0d6c6e713da0b845768bad0f12153c3c1847d0f22110a0d5c55503361d820ccc5591029065e0e6801d1336207a07bc99b103d03ae2a8881708261e0a041c229099a030431a862f01d6207440f80a70162176404186e102b2062c28581cd003a1bac45c867d119a129425a863f154a09943c48aed175a1ed42f984b6810713340e6801d018218d440e881f0162029c3178197099a073400e80c1103a207c05880a70d1e03dc0418759115a1c220cbcadf02b222b4394418b8fea081c4d5415991fa27b410387f481ef22b439440eb803a073441083eb15ad03a633384a50829036e2a480cf8f161df2060c0c10a82033c0e6801d154a207a067c549019e030425286670fda15242fe861b083a12a40ce84150c5e18fc3dd8ae3003a08a40e684cd039209942ea80e9103a207c06d80b1096903a641088c507d603540c640db8a9217f430986190f6a0d12067c78b15c61fb44f8847c819b20542288592819720841fd888c8183207c42d80b5018200740e680e90cea2082060c01d045207343c58b53102e207c42d80b51042266c060881d0f2619f40c240c38f6e188c2438bb4818303944be4095959a28bc0c640858d26120200ec01d104101ee3338c6080db0e141b8404990361adc1d981bd044d007600e881e8077023c2ad403994c2154a00fc023003e205406d8965188100760cb8049039e07340e581c9003a006c00f802300720fac3f880c10092073401c87f107d607240e7801d0046006c0e5807b0c9e00e40e481cf045201240cb801d007602cc05a8967016223dc2b881cd0396133404280950f1205644b6866b0cc201b44ba407b80f606340dd81ab018602f433384a50bfa1544421881a8183205406d881112ca06340dd80bd0cce129440d85fd0aa2210a036c743019900e60e481cf045201240cb801d007602cc05a8967016223dc2b881cd0396133440e8085007201b404a896d019625d43a18667146618543aa80cc812b00ec011801b0962231c06f8095118e14c425883ed175a1db42fa868f09162d2a04ac18d0376030c02a84810fda167c40d406d8046007c40a88f901b625945908067091e03044b6833a80771f043dc88f88073008c00f801b0c62193c319881511f2036c4b287c11882049c3d4803910361f2c01d80bf00da01a2042c4b10352142433389ed077e011410c80b90bea1fd41dc88f90c6218cc3e087a8810714240d386350c5e26144f64055891e2baa00ec055000a007440e80490ae202c405a80b312ce08a40e684cd03921fb40c58083039213340e68229009215c405880b3016a259c00e881d00aa062c3338005039e072c0d383bf13da021402280cf08ae08642aa854f0dc217d40f4855a810725b424085490efa020c40d83310e46025202ac01d103a02c405980b512ce15c40248229039e07340e584cd0392015423f818b0fda03ac001896d090219942a488151192020c07b881a8317123c575861f094a199c25a8a33091e2bac30e87550c2a1ed406688c701be06341f6818481ef0ee412340eb81ee2bb2066c861112225d4236874c81971e243c5896d11fa126c25d405580aa1fb204ac81b016202cc0cb81cf0396133433384a5143e318426384130772023c01389ee810719a43e583bf1585015602a80b3016a259c40d8aed095e20740cb81cf0396133433384a5010a1e2c464877d07721f2c39184c70ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x207c0e68aa4842f252c40f40a1863a028210ac94716822d320f4c7ef0b05075e4e08926838b122c35541c3977617b20d5c7ef035506fe34987890a0906f65188362836f208414883d28097206c0108023009504ce0bc8a7a81ef114458140f3950a2a6a077c7bf0dc90326410817111290206410828b110500ee040803b099a03243348a3281030204058881e819302c440f408180760734266866911c203bc01d84cd0cd223840408821019208a40e6881f016a02cc4b387cb12da03cc3f785510f0103ce410881f053a2c2403489c9103903be0db896d103e02ee410829d079a15443f780b881032084040835f06c2197c40f4081904200ec0e684cd0102207c058829d079a19a42a88a330fde23844b680b98f961e02040c1cd036d01e6125813080df172c52a404b8662297a01dc821102e03241188229039a133401d804b103e02d405980b111ee2c041f686671466206c1988bc1008a22a428480f712da01b60c2881c80d7124c271404b90420a7440f403b904200ec14e881e807708a40df8be71042205c0648231003a2e240e781cd039613340e4803b077201ac025806b1646206a025c7b706ca068435e881b00ee10bc522881f17521d5c1988b25061e285c203806d0cce28cc56f81bd12da106409985550a9210ec42181970902127c02583ed000a175c49381bb01be22d40c6406d90420ff4156888a80d700ec1dc822917fe06fc5f38c29104223b451485610016032400e8b8917b6073426681c9103a2ddc03589a30a1e08441578a7110f601b440e803b077208a40df80c9039a1334034836503420fb452286cd07a607042e487ef176a04ca036cb2b0d2e1d243db806906ca06841f687e3148a0f4c531898f03822b4c2038ba90fde0ff40438769041a1e044a280df14b615240c38af111d6019c15089c7028101ae058881e80770734035803b103d01ae56b83ed035a20740648229099a01a60c28773038229141b2403b803a00ec40e82eb16f22ffc0df8be7185208a44768a290ac2002c5c48bdb039a029c058898f13462eec56982af14da29c40a8887b00d200ec40e83eb104101a64458a77041a296c341881b16822ea45918b2b15e22d341508947119e253c4978b0b15fa2e845c88a5d16c22d545ab80bb0dbe09fc4dd8b4702d62f8a01dc1c9099a0734114801d102e00ec40f80b1016606fc0648231039e072c03c86670f6e061440d88c707da1f8c19880df159a061c15a82dd094e131c2ad80b9011e222c040807c807706fc41081cd0076032426680690ee6207c05381c080d30fb4114818480770f4c3f783f107fa207c1148817039e07340e581c90166029c03c87b7030a231c3f180df031a2b340c3806900de01ac07981c500761edc33384b10a8219942a483450cf6070c288863f0c762abc5da806c807700ec0028095011e02f4077403b899a02c433381cf039623f401d40798162199c06481cf0396133421c878b11fa00ee47f8079008a00ea0e0c749034225d40e041bf904207340db835d06b6197c40f41b7954a207a0bbc04500ee08bc19883b304cd05ae33385cd106a053e3f78c48828328a440b8815142a2d72080c8fd018103ae1258b248087205c40d833d0086099c01d80268193032440f40db87720ddc3c140cf8aaa0de43be40c982d6208408081cf039602d405989671626053c1dc881b066203ac06d8555011e033c01388fd13de011406440db81d60734410829d01b60f4c1f6814f039608a4080816b016602d44b38b13102e073c20980c90a12141c47e896d019e104426540eb839a08a441081fd04060a7406d83d307da06a40cb40db829e0ee40e588211036147c3e484cd039a08a4080816b016202cc05a896716260a740e781c907920fc406d8667146606dc00287890efa15542a780eb006612fc45484fb0a1a127c0a0869502ee037c3b388c70fae1ed20bbc0950e6e07a20a0c141000a06a440b881d02ee1d4418c8a09037e20520bbc1d7012a05dc50741e98f6a09ba0ebc7b712b106fe3498134836f199c1dc88170162073c0e584cd11fa23fc03c808f0825053e26681cb020220840b580b1016602d44b380a71626205c47b829d039e1e0c3bd878b0f12155447e81b707920fc41fa866703ae22a43ad881b043204c442181bf103a053c0f48751141221f20f4cc5b057e10a458a41b7814e05ac08080b3104202d44b387830f161e2447e877b0aaa13340e581cd003a02c4589881711ee0a740e783d3036e01140a1855b042a129c279875b03ae0b6c40d8219076e06fc0f4881c842b13343c5878911fa02c428086370c72248a0a7c14f06360c3a0f4c3e3029d06fe47e81a10fe905ae410810104520734266881f016a02cc05380b111ee06fc410829d0fde0f4c0f4816b08e22f220b5c749179218cc3fb866907da25d40b5818483d3272440e41bf903e02d44108101016623dc0e6829d0fde0f4c1f68229037e18dc31c81e912461dc40c241e9939220720dfc81f037e0cc440d41bf8392073c114801d0202207c0538821053a02d405988f7039a1fbc1e983ed099a2e24058896717ce2ea40df81bc83af28cc012c96d004906fe3db881b047a2c8c187815f103a097412f818504862eb43c580df11fa16ec05741bd9346208414e87ef07a60fb40de86330fee1fe40df87710a2e04c45eb815f11aa) (q (ReplayFast.packedGroup 6 0x5e00b881e80672dcc20e80850ed9005e01981cd02ae00e400b87cb0b0201a43348033039a00ec2a88a4b0afe062c4f08ad70176019427a81af07da1de44b6881d0bf6123c1ba8adf0d1e246c38140698066019440e803b039a08a401c80170f96208414e81af079a1fbc0ab855101761e243c58ad707da19a405384cd0f6e1d2434b8069044e0ebc125823f0c5e24dc1a6858311e61c72032c033035900e601981ad039a08a400e8033103a22b45bb8a290ac2002c40f80a7131e2eec1578a7110f602c44d18ad314da05442878017102e2ea44768be717b600ec19f8b89039e07240e584cd104230a40ab829d041a296c341806500ee0c3c5a0875100f600ec032833f103e208414e8077061e029c01981cd0396205c1478229103a073c26680a5007101ee59587b70d2e2bc45d6844f042a2d3411388fd119e18cc327864d102a05045998a69169229745c88955125e257403d8023017e295c544407b96ee20745f38bdb181e2a9c0ba8ba116fa01ea032c81d039a08a401988ad102e207c053803b099a1edc34b8185175a1f0c3c382270c6218cc32886490f5a1e9423c823f105a119c36a406381f6203202dc591142500ce01988171042207c05980b511ee2f2401d8033102e1f2c40f8821016a02cc47b833f053a04c418787510f6e1fdc01d84730c6600cc40b80170f96207c334858113c21544410829d045202d405988f7014e07342668107013e20744ba898b188a02540c24039862a0c7c40a86f9165e18a412980f480672084019835f06c2197c40f4033903e062c01c8033102a072c410828f00760cfc0e781cd03921be40f68063062a010e597829e80732ffc0198a1515220274005881513f630a44108229002e23b45f38bdb003a2e24595803900ee047440f8ba90eae263c4d1817d0a1e2eec62b8a7114da21ec0a88945011e2cac0198a15152202740058821003a00e408e898f1776315c538887b00ee1d5c0be8a6d02a2251401d833f0452207c0c5830f0a1e268c5d4801717fe072c14788ed17ce2e240e681c9099a016c01d833f007201dc410811d02be08a43db84cd008624cc0e0826e80b72da452d8af100b615443e581c1030a02543c0405b96822d3410a8c2910422f6c0a086f9166629a42898b49129a2ddc35a831b05722d545ab845d11ba019402d408f903a2de4175809f14520f0c4268a5b15e20a840ac808e813f01dc410866700760cfc08e815f103e062c35e86bb15be005c26685510f9606842038835109207a204ac7ef161101960da86c280732cac00b822916821edc5ff8033142a2a4404e800b102a30a441088ed17ce2f6c00e8b89039e07340e481cb020e0ee43e5855714e221ec01c89a304222b3c5368151128a02a45b48a5b15e2019404f8229003a072c01d81c9039a073c00b8821185200cc40a8a1517fe2cac3db810707721f2c01c89a315220274005855714e221ec1088acf14da05444a280a916d2296c578806516822d3410a824713f60cfc5c482eb012a29dc05680a7103d02b653187b7020e1f2c5148bff131e143c3a482f7135229a447d875d03e62ea41c0409f96ee207c053898f0a1e05045d4851280cb28a44fd88ed17ce2f6c5c4881d16f20bac14583eb016e02b440e83eb00ca027c42340ad931e143c17b8ba9054102a63db81070086029c40f409581c60a0a021c01700662854548809d00161f2c2ab8a7110f628a440a8b2b13f62f9c4c78bbb159e29b40a8894500861d244958b2b012a207a021c0330f9620540e581cf003a08a432687b7037e0ee4123882100760cfc2668407130e120461784b1103a0a0c0b540398f960ee405680a90072010a04ac01d103a0bac5bc898f17fe30a411488ed17b62e2405883c3152e296c578808f17520a82047c8d318722f3453b4033845200ec19f81cf0396133428c80950f8a00cc410835f06c2197c40f40338aee207c05380b30316193c228866701b6178423987f7006614e44ee8303018605345d287b310862e0404782b50b7500ce00b881f0162029c33382290a32036c2f087f7007611cc00e80cf103a0bac5bc898f17761ab404e800b0a1e268c230892d14e221ec2288ba90aee2ffc3e28b2b185223b45f38bdb1712298c0438945179a29dc15d88350fde207c5e682290a32036c33380a708a2193c0c587c500760cfc2668077176a2efc24f818f080e0f0420a803303661202019c81f014e1144327882100760cfc0e781cd0392072c2668bcd106a0fac3f78187031a019c33d883309c223f45df84e9000a04c4493803303750aee5d287b315a608344068a5b15e20a844698a8d151e24a4562862108ce239215ac9e7177d06ce06f85d681b718fc2ed8bb517c1033e228864f0bd617245da4095812a00ec19f8063903e062c0314095839620841478229039e07340e4803b099a1ee440f8b23014e062c11e8751063e207415a86650fc6292432783ed0d120f4c4b684810fde231c00280df031a06cc47a82311566036c0678094856b08a4266881f1646029c3a8881d1492193c34485f685070ff4141428f876e147a141c28b1551097e0718816817b1a4c5e340b7848e10f40b080bd016e0632113c7490d2e25d4203844f0901005e113825e8023005c008882106b61ae212fc1cd1042097c1ae8aa5103d097e32f881e844f089c1ad8820844f) (ReplayFast.packedGroup 6 0x207c14e81bb0e92086c61784b702c613cc4da8c43188e0fd41f88c490d2202b43d88815020a0024035893308a607c40f38a188013143427384ed13861fe43e480088127003440d8093017e2052049c993012615ea060c6930edd0036006882081431c3c242400d801a1732046c323037e053c20d400d9036003400b856680e308c4012401d81d6207a006c81b103a0a2c333864d003a121c00b881f00e200e400687b7037e127c32381d6801b0a2c32684c5002e00e4255848700e20cc41d28223022e127c32389271382028440a800d055e02340c789348143109c07b400d866212ac23d800d13ce00b457d848708a6201c26c4071802e15d425d401d8982206c40f8331103a0a2c333864d008a005c1d2801d09761edc1b2810509ae0ee4213885d007213ec05080c1008a206c08280a104a20a2c00b89b506260cc41068039161a058c42e8427188e277c0dd843b189225b4002869b0efa1554157855b027e279c0fa896902962594291807105b103060df80c11382139c49340a187fa0bcc432404f910a30e200ec81d003a19343338017074a0cc440e828b008a0284082885d02c62c344da8039041a04bc556824d085e081424e84810d3a2c4c027831305162ab40828a430e42310c46083f507e21554504813f10860eac0dc404f98862ad416a8ae7009e03fc615434196da208a102c7ed13bd007626087b7037e0a44333864d003a215c01c812f0682081425d43418fda0d0226bc5a30b4e100c4834341893a304a10ec63f0c761e92080c1fd02010286333864d102a067c42d87bf0aee2ed410e882109fe20841f3829110ee0d541ab881b014208f4260885709ad028614884c101420d0426b44ff8fda1274240881b176a0a441a0801d007203da26bc01d09ad13ee1198c3489eb069c0fb832289e708f400b8b0c868308f400b834089d3157462344e38fde106a26fc24b133111b6125862488471a5c21142e987da0c8a103c50507da281208ec54510b103063db81bf0c9a04bc26d80c108da0ba410384810a0a174c08e44d78072056a26acb1f092912a659984a8899b143c16e421d843a08642cb44bf88421c3a123c2a909522c7c5998b3f048e2caa24dc6c9093512ee40a85390ff9088e1aa8222896f1fdc25c44af87f20d3c34244a9863a0eba035c74900d5109640a85390849086e10d821900d504be10d812e8937145c2824429802e2a8a0eac29903aa12021bbca27102e0ddc33c8428892f0ddc146ca27102e268c4c7850f0cf20a3224ac2a914ce0d0a242c8db172911fe531841288f32adc5b744778e5a2e245c644718b0e1e92236c64d10d90f5e1f883dd07ad119e0798a63010d118e40a80ad164d01ae326806a88c320e43a88af2809f019c02786f310450746338866703a1115e1f689b0851b268c146842881eb0e6407a44439712245202cc3f900b110f65a8881a887309b419d408f85b6023c50a4377944e0dda1d7c34304db2d045a4426984da221c134426b84960ebc135442f90420ff44e544298842293c16e439186a60e42212c8150f8a066216dc2db06c6291c43781c2883f02c40ff81d088370fb41e944198d2622ca20ac8b702a63072209c70f172a0bf4208c8db075910364d1850f0cf10fde03b830e87930cc411e8862878730744ec82e08783041431342f38292051459c42ed92ca0bb41798b2e80eb0fe411780748763195c40943ad94ee30721c0ca81013508461088363148e21bc4b84377828628c4523808f142a25c21b8c371103906d616e8421142a16cc0da8a1286e31a5c3f183ad0529021649d8084851f002c178887b01e60a3a05dcaa501750d9e0a1846086872d8c52e433d96c62ac219dcb631299085657f8214863b2bfc5a7430d95e20852183caf1169d0bfe54c8a5a85fb2a6461e42f7950a2a7204ec09d14dd0bc604e8a7080170274005405780ae200a170c05710190b7602b8a6c85b72eec3fd42bb97761ab2108c2110ff50a7e3e2829e8483004460488208143028440f42218482088215cc81f15ea20820f4c1e91039029612580a4856b1654410423b876e17c210fc23b043d0abe1ab89bc854b2eac410426587fa28320b4c34f02d1068e3fc8264833b1aec3454195833a06520cfc19f03450a863738706853f14e44b686970fc61dba042c87b01090a3e1d38ad4810b021456a414384221ab2079ca77125603ca02ac60d00a9040e22c8b1681cb040c072814285071f2439b8a3484df078441342538d460ac20adc8150382216c07b84808027004c0ad4247903e08f418642458f92159211fc7750edd083640f831b061508160828627003a15d20f4c7e3183d073e5c489fe839b304441041cb889a08d426b41c188a20f020ddc5cd0cce25ba0dac9fb102d06ce20d8425118d06be370870a835b247c2cd41a190420a741e9418d96be2d04488418b840a0a3a0bec3b1083d05ae45b8a9f0b9623ea0afc0e30432140a0acc81503c2240a098c82107d20a9208ec68d08f903ee5ed8bdd0f9903d6122839081c7229426f40db8a16194c58c40bf802e15d205bcb990e6a2e6a056c74901ed02ae4f380aa81532d0440d82151292260457840a580ee250a04fc2771101025622c8476811f205c51385b30379021604383a680f7205c08280e280d31edc34688de80cb1aec444403b9076165a01cc7511369))) (q (q (ReplayFast.packedGroup 6 0x1efc1e2846285131d243a88288852f298c16a401390420a5c00983d085ab1c3c1da42cf85aa0b3c1e942cd842229ac4c78a81172a0bf401183bc831b0b4c16683d2822f0d5408b818c812b14242dc8094893b027412944958d32019c37d82bc892302c419b8308890707bc5d9443d902e1f2c2b687491492282c1c588a30e8e16bc47e854d15c2122421e441b931e106a031cb411692018a221c4350d9d10f61a886aa887720843bf81930c3617f20f2c1e504ed106e531885900420064076841a884f0aa424a8021003203b45ca43d7931e0f5a031ca63131e14bc28780628837143c2b4440d931e103220ac91d10a10fbe17583ef1039102e410881f0f96217c1aa83570cbe102c58642f594c627e417a83ef082910461a3843904fa2992205c07711a10fbe011884b154d0f8e4978afd05bb2f9c16e43d79346143c03143b58136104417f438187020ed21e5c7590d410ed6513881705c60ed445b438193d222da0c6cae510e102860c683810142293c02b43c991da09fa1dec13d05c1043e08783b7816602d455a4381890a063653b8a81172a102c209410f904205c41f7826f002a043c0868ae91189023e15d808e801b0034410414b86de0dac43341478796048a0a2c149028a052c0a3818c86cf151414142af97962ffc157400d801a28ec40f4365863a10e4141436380321c0405640e1876e038219ec56d18590c861f183d281c3080407041bd837a0b6a189cbff12310c2e1f38c6285df198c337882c85931ac412282c885bb2f2c47682dc85072c7c5998205169224bc0ba895d011a0a0a14fc24715160a7a150cc0305410b764ae82ae853f300c14f41bd93b206f216cc2330ce50b2611985bc81a308444ec80d0815b253c4e9892f01590abe123829f97f20a7c2de4283848e2bf414185bc85431474119429f923208ca141cac9046509fe55f895e84f32e4c5d1426d9722254a005c00b127d094e005887a848f30a4492424598521aca119cc29112d0896033848284472cec40d421b95b6205a0b1c8c702c5003e007882081cb039440b421984221332103c28b07ad07f625788208097012c40d405783ce015a0f8c4d51035079e16d82dc81df03bc40a418f903e0a74168830a82f705c41e740d186ce0d8a035c7cb0b021ea2006c821103e05ec0aa804f04a2079c0688bb50b9a013c2528667124e063c0d180d104a2208440f82a110361324277806b014e0ce40068321047a2062006c1bb0f6e1a5c3d287f70c1e18243a0800c83cf207440f80a710421f7440d41bb8f5e1f1c0834191919e25420bdc191102a1ee42bb864b0a7227343f185390c9605ec14f41919036208442b881c831f208410b881a82f707f42484163840e1daa0a7ca7712560e02027c04f1042206c07bc0170acd017e3f18bad12da05ea027c0f71042206c00b804f103e0cc414e8869103a15ec2bb830500ee1efc3d28639085e0874126805f01ee208440d801702c6013c40f8bd106620a74434881d0af615dc18280770f7e1e9431c842f043a19dc3f789df037600e40a7818f0c960b242408691001a249c253805c829f207c410829d06620c1412683d081ef206c00b804f0aee192c410881f06620a74279806b104a00e40ca807701ee1efc22887a50da61b4432289890382136424084870ba61a3423e40dd8fde19da03dc5c50b96053a027c04f1036005c06e881d0f96207c19887ab06c9013e027881b03f2205403d8017104205e406e881d05160ff440f83c90662272c0aa8b39083600e400181010f561edc27a8a38820313040fb810081bb208440f829d009e0ff440a81791396055420d87b70c9a13040df8226811b2e2410c4081903e0c7c187404f9036208400b804f0102207c0b18331053a13cc42e8039104a207403b87b713520232040c04f1036005c410864d0982207c0b1829d0072101c3db808c809f205440d80170cce1734410881f06620a74412824d00be06ec33385cd1042207c40d8163188e277c59e8c4307f213cc5958017053a00e41988ba9142a2a44005892b14ee24fc5ff8b89131e193426082db080e0bc462480f3128a0374540809b061a013c40d8821103e13cc2e6866702c6311c2608017053a00e4326840718920cc4412807712661a443d884b705060d92027c81d16f20bac467894f03e228a4027883f048e2e445d08afd0d5e20741758b7917122ccc2548b9117422bf404088e702e9037650a898f05b620544fd8421110a2ef2027ca15102a27ec027405f83ce20840b883e901ba0f4402f805d077a064210cc91703ae2e42102cb8912a6253c5c882eb16ee12a2075c17701d62cf20f8c7cb0b7d075e136833c839f216400c8700834b29dc0f9850f04c1063e2bb87bd0fee1e92025c2250095063613c82ef05d9008e547861b151900860118021087905de0d281a71679006e0fe82031679006600c801b0879054e12989e4829f2c440a9412f96562dbc487833c81f7110c45d4081985220740e788bb0d4e258c04080fa81d725b416140bf8466086436740ad95fa30a44e2408d83761734333808c812705d40c686df04fe01bc130406b903e024c00483f9053a01ac0b88c43036226c41f683650eee0612049c81d00120fe441a406b82ee206a007c089001d00262608008801b041c12286d88013024c0068821103617343338017074a) (ReplayFast.packedGroup 6 0x2ccc5a08364838328a420683af08262ccc18e8439015a0f140eb419994ee23b44c782bb14c612745958837061a0f5c17e8b33063a10e405683c503ad06365198ac2830f2cac1e281d712a224bc16e8afd16b62df45bf8b79083617ac50a415b902e2c4c3e5872318c1051e0a4803d027d02fe0d480bf13d904ee03b8b25103504d6125832f022f0e5c23640ef8a1e268c4c78a6b01a2125a03dca1503ce298c050814080532f74264401b80362054014881d0bd601dc120881a80df1d242288941027500a600d83eb051626c200dc01b0982006c40f88150ffa14c4067881d052200a401dc81b002e00e2014c01b102a1ff429880cf103a0fac06f85770c9e03bc22884db09b209cc033815b030e07241d2401b902a00a42f5801b09860e9200dc029102a2ea440f8b2b131e0aec531849d013a284c16d8087128a2a8c1d3830d11da2f9c01d8b77119e01bc4d1850f03ca015c254811717fe01ec0f7865d0caa04d409180b3016a06340148749102a114440f807b03de2a8c4c782bb14c6027450982db010e0e9c595849d128a0c3401d8b77119e01bc28789a300ae079425481170cba195409a8123016a02cc5ff8b4116662d244a08ba90f8a1cb44a8801b0bd61af422887c508c21d2434b85730f36158c370848909ee25b448989a48037006c5be8b5b03322bf45748146833325445ad8afd0d5e0b7449e8bda831b118c2db8bda828f1abc5ed82dc8037284c40a801b02ea28a42cc8b3c826b2ffc3a4845117521f1434b86cf103623b45f38817026a118c2058bda80f7205422887c508c21d2426c852900f5045e0148749102a11444a0881f0f8a1a5c2f587a100f6045c15288ad0277280c13a8349134d04d640b843d1402103c36e87e50fd220b203dc7490d2e20543e2845109b206642448531026901be40a8029103e17ac03b80b112f100ee595898f0576298c04e8a1305b6021c55183a7102a00a45a08bb90e9211445d4881f0f8a1a5c367881b0bd601dc24e8945061a23b45f383eb0922266c4e489a30fde143c4a081e500ae2ccc2088b4900761d242288893022e199426c89890dfa065a01dcbff007607bc03d8749102a11444a087c50ada166421a8a0b11fa115406f806e80f7205c514812300360edc0eb8bdb0cca118c479818d05a2285a01dc749102a114440f89410f8a1a5c367846109b200ec4c486fd102e0b545014029903a00a4261881f052201ec01c881a80f72074014881f1336130c40a845100d204ec03d81ef0246205c1d2833c80f72054228806900521f1403d413b903e20543e2811700f712f448485630b8500a603d81ef1656263c15d8a63093a027450982db010e251455183a7061a2de4467881d11da2f9c40a881f1336272408b8bff0276206c40e83eb00f607bc40f88151336045c5d48bff13922cac4c782bb14c6127404e8a1305b6021c4a28aa3074e0c345bc88cf14d60b3c44582eb052629dc5408147092200a442a41479346143c0f282e1095225440a38123076e2f6c49782dd15fa2d6c1e28b7c828f1fbc40a87c508a2205c2b685990f9603c45e9866d13c21204391899e82772e241758ba9028e1d5c42a813b0051051e4d181e5095202b45ed83b70786051c40b411786be0d841c7847880f7206c40e8117103e266c1488ba90ea22cac4c782bb14c6127404e8a1305b6021c4a28aa3074e0c345bc88cf07d623b45f3881500720e7405980b5076e268c47b8bdb03ca2ffc59984a90382207c40e875113922de4228807b0a0e138403382cb057d0a265be8b8d053d07ce40f835f06c20e3432f880e83832e2417580ac80f72ffc3a8839d0a1e207c01c83b717b6268c5d48b2b131e0aec531849d013a0b6c043894515460e9c18688cf0662222c175828907ee29dc4a8807b067a0b844978a2905620b745b786d6822f206c40e881f13921fbc01d88171752284c4c78a290386266c59582bb14c6127404e82db010e251455183a7061a2de446783eb11da2f9c5358815022e207440f89c90fde00ec40b899b05220fac40a845109b2019c0e0881d0f8a0cc40c682cb092a0af436886cf06da01dc2a58442822f2e24198888b05d629dc54081f30952274c25b8bff015a0a7c5ed8b8d022e2df428783af078912de1af83610cbe12da221c8f3142d00ee40a856d102a1f14228803b0d26110a266c48f0dfd0a7e57e89510d5e257414f44c997ce23b4503416b94c6284c53b82e1102a05ac35244798cbe20a21e1c3a5067900ae229802a822f07fc410885f02760d5c08b43af931e268c20683c2860f0c1c1d7416d83ea076a06cc0d902da20020f2c98f03c90ef61de82bc83cb143c25741dd83ba07920e2c19d08f207120bdc17b104112de1258308824f078408281268083041411e8041016a2882257ca6314260b6c535881500ae12cc0f941038aa219b40814483880e269c0f7848283e72e544bd8a6308262e544f4807a8033298c0ba81f3003223ec3ae448380ce1f52026c04d0b6d11e656f80fe80df1fd42418ae0803705d423c8021003601bc352441b93462d04171841a88c72e245958b41103602b45cc8b9b13f20fbc39f8545172a0a0a230c6bb0ffd0b5640a882115ae06841aa83570cbe0e9416a81ef0c9e051a16ac749102a11444118489091e158c16a43c596820bf44fe852e877b1a6423042d5902a)) (q (ReplayFast.packedGroup 6 0xa7441e889b07da02f45d88861044d005603086bd0389004e595898f0576298c24e809d0036042c0778151128a143c4d188ed17ce207c01982911392056c4fd81930496221c126807917fe1f2c5a08a29081a0a5c1868bb900262e2437c884905d60fd453b83af17520194214810502da083422e8347023a0fac00a830a823b2f6c0568283055205040678b7880cb2e245958b41131e0aec531809d02a2103414b8bb9093a2514186870f11da060a009c81f13920ff400940618f6e0472009ca630066207c085815b032601e43e58a290a1e29dc1d7807704962ea41dc8bff049a006c4fd89c90fde0a441f580ef0f6e1be417583f5059e0b2c00984a50cce1304022803d098e06544d588a70e321c8c284896d00ca1df456f854f124e11f404c8188802704fc4cd829107d60d5c1b6830b0026018418082c4827f2f6c0c38429020a08744da81ab141204fa0c3cb2b1682263c15d8a63013a05442068297177212744a2830d0e1e11fc5998411030d06261128188832700cc40f8331002e22c20c1c47f078a2ccc208808d03ae01bc14f8b79171a033c5bf8a150835043e5a088ed17ce109c1e289d3021d056e4e487ef13360a4433387b7102e1f2c2c08551162601e42d48231008a0cc41338387020e212420a414796562d045dc842708c5047631e84470389042e40f801b110a042a087cafd16fa2f2c5c68bf9151600a416440cf8a32033a085c81f0066205c3e580790ead008e011884b07de303c4e98175030503c65d483e28193051c40b406f9682206c5c482fd078a109c599808d0511018e141817716ee20745c4828309520d8a019c01b0066041440f8063021a044440b810b0f6e004432f83a5174901b640e87490d2e1edc4d486d90eb2112455d86fe80c7006c40f81e100660434153811117fe041440b810b0f9630b403181a703ee151c3c58ac30fde20d433b8b0900d9018e5a08b2b131e298c0478a6b102e206c03b89ad0a1e2a8c4d18a27081a02845998b490576127441b809d010e0e9c1868bb908222ea44768be700c6064c5ed8bcd103a2ddc254806f17322e6c4fc872d0e7e0d9a037c69711b6143c03b8ba910361edc5958a63131e25442fc8b7d066220f4111805307da01ba031c81b131e0aec531849d16562a8c41b809d011e021c1d3830d16822ee45358817135a143c4d18a27081a02842088b33175223b45f38a770cda018c4f181d70192205c40d89ad0cda278c2a88ba90f9623b45f3810f13922f6c3f7880b06ea2e6c0568b890662014c0ad40c9903a2ddc4758b7d16b60a7c5c68b890662014c0644033903e006c0198bf513e500ce40d8033103a1a5c40f87b7003603c40c9811d089e0fb45d7411d931e298c00d81e1103e215407780f10c4e205c2878aa31346289c20680a1057602740a883a7165600cc5bb84a904de064c24e8837061a233c40e869709861edc08e801b03c221540198627102e3174338826f09860efc064411d853a055c41e84f907da2ffc3b28bc7044e164450a805717b623b45f38ba908c503c640f801b04de02d405980f10b6e2f6c14e8b8914c6078442a80ef14ee2a044768be7131e0aec24e8b2b154620dc04e8151074e0c340198b77119e207434b850f0986268c3db8b411772109c1368ba908c624bc5ff895d09f219f43b28bc7044e164450a8bbd05c20b341e28b33011a2df457e8b8d17962fe416484c917ba2a2c07d8b99173627e417a873f0239060e3408b7d0a360b72078c033103a006c62e8671103e1edc3f684a501e215242fe843b068903c6019881d0e5a298c00d81e1103e21540778a771502263c15d849d16562a8c41b809d02a20e9c1868b77119e1d2434b850f18ba19c413780b50166130c3db80bf0eb22ea4064881714520ebc5a083c51772109c5be895116b62bf414e881d0e921a5c1e88bdb125e0b745ff84f90cfa1bfc247819681931fb440e87490d2e03c458988fd0902084c4c640338036078440f885518ba19c413780b50166130c1f580c905222c040c189c90fde043c5518bcd0f16008c4768bff17ce2f6c4c782bb14c612745958837013a03bc0a883a7061a143c53b8549150202e45ca881714522d0459983af177210e445b812f0332008c5318a770f16152405c88170a1e28a41d7898f057612745958837013a03bc0a883a7061a2d045dc8a81172a2ccc21c89fb0f021f243e381f7034e2ffc5ed87b7094a12d42fe861b083a238c01981890ed211bc03386c917520bac0c3419997120bac5d480ac8307206c40f8bcd003609bc40f80c911da0a4405a80b307d62c045ff8be713921fbc0878bdb131e0aec531849d16562a8c41b809d03c221540778151074e0c342878c5d098629dc540819914c6006c0f0881f10aa03bc53b8a8104de032414880b501660fac5808bff18ba27240c187ef021e2f6c4c782bb093a2cac5518837013a05441d3830d0ce2130c0ad89fb03ea07043388139026e03c458987cb13da31842d1833f13aa30b20e0ca29081a104c599831d0872298c28783af175212944e486f905d60b4c0c3833100ee0fdc1978a17063620ac14283ab04ce011426389ed0e461c342b7419997120bac1988ba9033227ec0e088ed17fe2f9c4c782bb14c612745958837061a19c44d187b7027204dc58987cb13aa16fc5d2833d0b46285445382cd167a) (ReplayFast.packedGroup 6 0x144003837f095201645ed83b704dd01664768be717fe2ea40564051903e20740158023102e0fe40828b0704de205c1d983f9020a0a2c05980b512ce0f64159822b0cbe034c07380c902c1004614583f9045e0cc40d0800f00220ab432f89b480672f3c1ab8291076e00e425584870616279c1a0402b80560144003802b008e00cc01183c080a324c440b4033903e00ac0288023103a001c015804711d21edc0198105094a2d943d287ed12121af45da8389090e265c2678059076e09ba02cc1bf11fa2f5c38c81ef07aa1402028c931102d011e5398814806707fc20f80b1020a196c212402b804620740038033102e011c015881e808f00cc40b8c59000d00ae2b688150afa22f42c287b7052207ec02881fb01960d6c1ae82e7014a197c35d87ab176a203c33681d312120cfc25584870942173c27e802b008d01464ed8b530d762ed44848487094201440df8aad1401014647e8bd710f207bc32986590eaa1d4c0ec88910ce223242d089ec8067207c011803303f2046c3db881d000e0a440ec8b4503de130c1db80510046046c01981f918b9014640a819f0a7200fc06180cd0ea21d3c3a289db04e21f245c08bd700ce12340b187870b8e25b2023c967019500ce0118aa3165629dc4c782bb000e24ac005883702362ffc5bc881d0a1e207c148841f134603441788467074e0c344678c591452103401981b506fe2ccc2548013008e20745bc802315462cac53b898f0576001c495800b106e143c08d881f083e268c06882f108ce0e9c18688cf18b228a420681b506fe12a40098b3300661fb42528bff13f601444d18a7715462de440e898f0b1a1bcc50a83b704c22f6c5b78b7d002a03c2028c26f09860edc5ed80510f6e06fc4fd829114ee046c55182e3142a14e4228858b05ca030c2b583eb18ba276c47e867117ae26dc46085ef0d3208fa028cb6f16fa005434082dd17522bf2023c81514262ea401f8039076e2f6c4978b4105ba2d2457e809316fa005201fc451145a01a424385628067207444a881e8047001c0118029809e205c3db806a8047001c40e881f09761edc0148023102d00a6326858104aa28ac2628bb505cd008e2e683eb052213042528101020a005c1e981db00721fbc58d8a37138217a42f3896d0181006e56086db158900662c486bd0f4900561758b5a80270bac4a840079036005440e87490d2e001c00983fb0f6e207c0198019053a05a44bf8a41089e061400d8023002e0e92011c7490d2e1edc4d4890d0da9006e2e0881c8033006403b8241000d006600a8007103e0a7400d4015903e225400340139036005440e87490d2e1edc003881f006600642608023002a207c019800700320a740094023853a0fe40988331045e26c402c8a4105ae0fb41f28185089e008c4d4863d0daa1124113848109a62932011c077061e014407c807d064e0ca403f4013903a122c252866709821d2434b87b7079e26c400d83ed0d761af45da8013030a090c2278405017e1d641e584810c221bfc43f871709a2140200cc81f000e008c40f8007002a00a400a881d0066122c40f8337000e1d2434b8077176a12b42a08017135a2f0c3c9898d007e288c00c4029853a006a011c075053a2a94008835d0155006e40e86970f6e0f3c4d883ed089e01b40c24019900a028a00ac81f112a001a009c81d0e561332003c81b0f6e23b45f3881f0066006c595898f0576298c24e809d0216268c077850f0982199c0a88945002620745bb8697019e285402b8015053a0cc45a0800711b620f41fe81571136026c1f683e517b60c345dc844f178e2e5c11388cf03de00640c58145175204745ff813f028d0066198829d1712015c4768be71656205c51387cb0b0215445d480790b52278c586804511d610a4204894f041624bc351810e800f00cc0858013103a2d0400a8b890a1e263c53189a3019e285402b874916ee2cac15d849d013a006c0778151128a1edc53b82e105fe0c344678007177210a40f083a5135218f422980190b0203dc6164019902e28a40a089fb166608142548b4900320234011814b1279008e5ed802301ee2ffa011c68116fa2e3459580230eba019416e400780262ddc595898f0576298c24e809d0036042c0778151128a143c4d18033103a033c50a805714ee0b8417f830d119e00545de88ed17ce207c17e8b33040a0c7403083c5000e02345ff84df17b61a044ae8ba90051001e5d48b41003600cc40f810b0026005453b806114c6143c40e80cf142a268c4c782e100ae0bf415d809d01de054417f8b2b16660c745bb849d128a0c3446783310e921a5c26087b711da2f9c031806f17b62e645cd893d18860db424182c704c6001c01e804704d201dc14386d4827f10a42ba411d82120e14092410f92ba043a032cb8f039e1aa2014cb2b05fa2ccc1e2808d16822e244768be715fa043c5e58b99173627e417a8bf90e7e151442c82c901f600a2030ca630a1e20740678a151346263c170805705fa0aec04e80ef02a20bfc5958b33063a2ddc24e8945061a233c1028b890cce1edc4768be7102e0e043e585810aa22dbc5d489e30b6202345be8b4115fa2e34357895d00c22ffc1528bdb036623ac087406196ee12a440e8be700c60a7c5ed88eb188e27da00ac013103a00cc40f810b0346199c26084a5096a005434b84c10f6e)))) (q (q (ReplayFast.packedGroup 6 0x18c148898f0576268c28780d105e200a41d38bb9125629dc0058837061a04145ed8ba911da2f9c40d8bff0dde309450a81e706fe104414180eb0bc601d2034cb79119e02b4154817700c2126413289c88043289c047828d05e200a41bf83a716660c345dc8b49087202b4141802100d1009e0318817020a009c1db826e804f205c082841f16562ffc0118be711da018c53b8007125627ec0ef8a2916822a8c036837f16662d2440d898f0576002c41b81bd05e22a0417b809b061a0c74208806900e612943f6801313460a445d487b717b601bc0df892f16f20b740138afd142a00545be817505022b740bb89c113922dc4165852316360c6c2f282c10d322b42039cba917120bac0568bdb076e09ba034ca77068604bc5bc82e30dde2852031cba9004623b43db8be71682206c5ff8aa3000e2cac4c782bb103a2ddc1b8829509261d243f182ab03d20cc403e889b03f60ff45ed857b037e13d40c289a3142a04f403482db06ee205c51382f104a6054441b83a7061a233c03184f1153e260c4fa807280fb001c40e8749092607a414a837116ee2ea401188ed0f6e2f9c5ff8aa300fa19b4515807f01620e945a18ba480ff15443e58b2b000e24ac4c782bb14ee002c41b881d17ce2d0440d8bff1346143c1a886ef142a0b6c0f382f106fe2a040798b3301360c74186841100c62f6c6218c4704ca246c17c847c80fb2a8c59580071256263c15d8a77001620dc5c48b411036205c514806d13f604140de837f1502107c1788b3305ee026c4d1831d060e0c34377841104da285417181a516fa02345c68afd053e1abc5cc89f912ba1cfc2a2824710b216f407d82a080e7098c0394023800e206c44a87b7004620741b8829509261d2434b87e3055607a4198822f07f2090416f80770e7e113c22040758a0e12344b7867103a22f640ec406d902e27ec4c782bb145206f42108885081900a642480f28023004440d4023869e2a92008c81f0046226c00840238046001c03683830c9a00a434b87e30e92124c3db819d0396141421186e917e500a607b802880db01b440a80230dde001a037c6970fc61d2424987b7033a06fc3b287630a66105c2268447035e2682036c0230022207c2178697053a0ff40fd81a107da0cc43a48007092612e43db8243030a01a440b80a50cda2c34029830f01b628dc15b89a10f8602f44e081e912ea126451987330bbe11ac30340698d2e1d240038493020a29ec41781ef098625d40e5896c80ab001c3778814807f04441ca80c507210086010820a8023008c0038011007e207c3a48567053a06c402a881f0022008c003803f1326205434b87e30e92124c26f87b709d61d943b184f700d21bfc0cb89750e76126430687330f86177c177892680ab205c2a88a37016602d44bb87ef0f962dd4565403f8986159a008c0230d2e1d240038011007e130c1a8866d00da28ac40f829d12861aec5da8389093e25bc1328677185d00fe1d289428023001c01186970e92205c00884c300aa130c00380230e92067403e812303c200fa02ac04f074a048c4ca81e1102900465958a77131e0aec003892b0016205c51481bd05e2119c4a28023103e2ffc5d486970fc61d24249899300da205450a89fb038610840a7830d00aa2e240278aa3020a0dfc20f8b3305c60c74097843916de023403a8b2b000e205c0118993102a27ec4c782bb145206f450a81c3084201540278aa306fe2ccc53b881f020a107c171892b00160bc42338945029e0c3418e8439025e2e245ff801105d62f9c476806e80eb2ddc37f8b7d171a23b403a829d06fa2a941fc837914820324131407597ce0a7c03a88ea80fb094453f40758f160b0a02ac007102e008c4c987490d2e01b41b88055102a04143db881f18860edc5e7818f07e20fd41d2836b06de28240d6405580aa30ba037cba9103e02b45ed83b704dd008e011881e80db113411a80e2804f2cac4c7837f0952004c0d2892f16fa0b7400a8afc8047009c40e8023056a0cc425b406b939e29f405980b503de2c044c382e8803b007440b800700d200fe40a803f008d01a6148833104960c3c18d84b704d60cbc07b811903be0e4c29180e107b20f7409a405987622052013c023103a001c032881d0046009c02c881680cb0a44198801d049612dc02980bb079a28dc4b687ef16e901864d084e31585016608480f703be0146198824b05220cbc25b8207079a0fd408b4027800e20540238291007e07cc4ce4023903a001c0138023103e00ae40a87bf08a2195c0cf842f11160fb42128539087e132c3c7857914b2213c261847d090e2e9a011c027102a001c32b8813103e009c0158b8900462ffc007c3311426263c40b881d05d62de45518b2b05760b6c1788253106e119c1d3830d119e253c00388150cae0a2c2128113083e268c01f821900722efc1bf8ba901660edc25489e717b6274c4978afd05ba0fe40074027903e009c40e800700a22f3440e4051851619b451587b70662250c03b86bb0f5604ec5da8053076e06fc1a88389093e28dc4b7839e804f207c0118817020a2074015828b03be01445c283fd0476222c0fc825f16720bcc0cd80b306420f7401e80e5004e0cbc10d4051903a00ac1758b8916f2008c5518b2b131e0aec40b8a29037a0bc4129883713f6041420f840d084205441d3830d119e) (q (ReplayFast.packedGroup 6 0x124c3f18a2b0066139423e806b08b6075204dc66d12de2dd40b98c4680cf019c40f406b8a12116407182370b690156051805500d6207a02ac0a300aa207c40a81fb01360292046cbdb11da0232052c81d103e05e43e5800707fa0a740d083ed17f602ac052874b00ce206a055c7190e421c7c43c8a0111f9029640e84930e5223c446188fd0e1a1c4c0af4055903a1bbc02a406b853a0ff440e8c0d0126195c3e580070cca1f8c485843f140601dc47e8853061e0cc440d4067847a059a02ac81f01362054051829d03f6206c1988007047a10bc50a830f0ea20c3c5d4800704fa23b45ed8b8917ce20742498b771546029405581f70a0e2504475805515b23094616825d01be16140484055931e0aec16d82f10a1e268c02a8253074e1a0c186827b125e257403385bd046601ac5e58afd13a60aa45a08bb8815730bc40e40a5903a124c4d340a3800e130c40f829d0fa20cc440d40a18662001c11e83a1053a2c34187865f0ea2035c048409b800e206c40f8179047a0902049c6570d11023e10083f3066a05f203eca1509662a8c0278b890576008c1788055074e07c403a83bb13ca298c40a89f905ea01f453b8133144d02364ae82ae80fb0aec01182f1142a01541d381f1102a093c03e807480ff01a415489d315fa1abc4f283bb171a2a2c601896100ce01fc2de4083903e08b415c407b902e28a403d407f846623b4035407d82a60eea03dc9fb0d4901b65c6827915fa0bec5e5827f00da01ac16c4075971a09e457e8bcb0792019c2de82330f1a01aa039c2bb037a023a036cbf9048901ae5fc831280d32cd418e406797fe091a032c33b04d9018e467826c80c30d1c4a840598676254202ac1e702a101462108150807700ec050404f80f62052023c127102900fe279881e8077008c0da4033903a1f8c124402b822203d2010c657004100a65a081f08023298c40b898f057628a40de8a6b134610340084027888a2642011c0d1011d00862dc844b0605007640a881713f628a450a8aa307820caa004c4990011005e1c08015931e268c28782e080271fbc014401188fe27ec2574007800e05c44104007800e2082005c1e7150100262468507137d001e00a8013103e00240058011000e22fc00b889b0945005e44d80168027002440f800b000e005440b889b009e17343f680e88013001c00980150042206c0038009103e004c00e837080430dc45a98895103d002640f800b09821edc00580110ff21fdc00a8817000e004c1b882910a6e07dc0d3864d0f16174c4d087690fb2115c3468009032a11f424386c9037630ca009c81f053a0054003800b0046207c14e80070016013c00a881703ee069c00884c100420d642a38012804717340278817056a0f343f7860b0a4100860278817117e1fdc3fc8026802b207c00a80230041009e3db864d185a100c5da848709362f5a011c2911091008600a889b103a001c00587e30982008200bc04f10e617340278c430fde0fe40144015801600541148011000e005c5e783e705220d3c1ab81b70fde206c01c88bf0b9a18e40148009032a013c322864d06721eac18489e70956008c02786390ff21fdc2e680ff094a103c23e89c30d0e1ec200bc011001618e432280150452001c40e8749126619342498b0f002e1f6c0134029902e1f2c4284027903a1d24003800b0c9a124c49980110ff21fdc47e8c330d220e943d84017903a1d2424985cd002e270424083ff06961c14300890101b9005e40e874909260a645298901119a10dc33b804f17a6205a00ac0150f6e004400586450c72001c2e6864d07da1f8c40e8291036e1fbc0df803b00450056008800b0c8a001c01082911036005c01c80148047101c62440158f6e19340808407074a0052010c64d103a124c3a48185126607a45878808802b25cc24086930105003e1328c428017003c003800b00221e7c02340138f320182007c00b103e206c125800f1126207401f800b06a60dcc56b400f9036002c08880070026002c40f881b0222077c028800b00221e743ca881f000e207414a87490d2e1f8c4d482ab178e159c261806b001d004e40b8013103e0cc403284b702ad004e00580110f3a1e5440f8007103a1a5c3f18bc70ace130c05a80b3001e23dc0ab400f8f6e001c3a487e3135230bc61282270bbe01d2005c81f001e002c003805500562072007c00b000e0054005881b00420a4400983b7007219dc1f3800f000e015440a87bf0cae067c516803300ce2ed416583bc802b016440b401395462cac4c782bb0016284c16d82f104a620dc00380f3074e0c3440d805516f2233c0108a77102a2d045ff8bdb00b2011c514811b083e268c28781e706fe2ea459984a91692004c049892f16fa005457e889505b9003e02a8b8917fe001c02c800e8043002c02a881c8017002c5e680628017018c14887b7004e002c05886bf16862e92005c023004e15443e5806305221edc40d80070016311c1db8b75017200e41d28ac30ebe08e2005c063000e008c0138c5905d62e245518b2b1256263c15d8a77001620dc1488ba911da1edc5f38b4117fe2f6c0df802117b6018c0038023004e31641758b890a1e268c2a8866d0f962a8c595892b131e0aec53b800b106e0a445d488ed17ce2d045ff80d105e200a41d3830d177201a45958b411546001c011802718b2) (ReplayFast.packedGroup 6 0x960b8829d0df2009c621840107ea0d5c1b4836b0cbe03f4091831503ba2be41d583c7110204b40948870802f05c40828b711846080409c8137013d00565ed8b89131e0aec0048a63013a268c2878023010e2a8c1d38a15177a013c0f88063102a0784007892f00f9000e4c782bb0012298c04e89a30a1e008c043881b161a10a41d3849d15aa207400180a91682207c198829d00a6001c02a875114921ee45d48b7704fa05c412080b5016616dc02681f1055212bc0088bb90f96242c01d8ad9081a095c3628a27142e02540384003903e0a7440d833117522ddc40e800704fa2e244c782bb0012298c04e89a30a1e008c043849d102a28545de803d161a10a41d38ad5009e085401788bf0ff21fdc3338b4103e2018c012800f00fe0fa40fe807b107a1f2c53b8017002a012c45b89e912f603b40018a5e805f263c15d800914c602744d1850f0046021c40d8b0d08520e9c24e8ad5142a2ef40278215103e001c02a8315102a0a74198808117522ddc40e827d171205c40f0802f0df22f6c020881503c2001c0828b710402010a020c817168207c4031800f125e2e645cd873f00f9000e0018070804b2e645cd80b70e7a009439f8739102e1f2c1bd403d800e206c01f8040804b0cc40038b99173627e455385ab0e7e1adc0248a5f034e00f41188ac7004901064c78a15177a205440d8ba916ee2074003827d17120aec0048a63013a268c2878023010e127455181e1074e2b540278b0d005e08545ed8b4103e2018c007892f17322e6c036873f077601f4020405f903e001c14e8331061e0c5441280b3016a02040b8822114a227ac574811501b20fd41f88c230aaa0e6c19682770756285c440823102562a843be404d971214d4553800e805f05c440a81e1074200bc02687d480b30ff414e889b16121064113400b96b6002a02ac81f053a019a007cbdb0322003a004c8210012001c01f881a80a3229c2404041803a2792004c00700122c8c40d403397ce0232007c92f001d009e1aa82a3043d002e497800a804301645b3806480130024377881c801f274c005cafd0119002640e8009102e124c40d800f102a001c1d0881f1042010411e8105053a0cc4586800b1886019c040805301660fd41f883150ea2088459780d7014a0492007c81d00de003c377881c801f20840048817102a27ec4c78a2900e60aec1788a15038601441298aa3074e1a0c495800f14ee30ec5ca8215020a2e245d4881f103a124c5bb800707460a7400e8069103609f411e83310082019c1548b0d00a6020418a875100c602cc010881f047a2c34059829d066202040338815008204141fc8241011e29043c2896712d6071c176825904b618b2010cbe700420e84005822115d2310c06b83db07ea2cbc09080a30249008640e849317b61f8c497808d15fa274c5cc8b9b0e7e1edc4d38322801f002440b83c11029002e0bf818104410026410881d00aa002c00782e50ada1f2c3f1890b0f722b44215802100be242452486f50011002e02a866d001601ac01985510f96001c40f80890122009c22d881b015a020c11e8b0d08fa246c05a800109d1009e336800b000e022440a83a10aa21f2c2d485b5029a0414104400f85ca207440f829d00ee009c40f866d093e05c400740278156009c23e843117a605c46214077903e026c14e866d0aa220742498007015601dc10180a1162e139c40d8ae10e96019a03bc997103e0a74172881d01261204013847d0b5a206c000869b00ee2c345e980b50aba310a055c81f000e130c3e883311035009e00380270e96019c40d4091903e1394000843117a6310c0bf865f02de206a044c1f7034e30bc40e406b8ba22a0a005c0331202001c40f800b09861f44198881a801700cc003881d1202002c3a580671035002e02a8c59006624040558aa3131e285416d82bb05e2119c1d3892b14ee143c00383a31346002c5ca828f042a0224048881f013619b42a887cb00d6120440d8083047a0cc450e8825188e02cc05a817f0441024640f800709ca00042188bd3188605fc32f875b0fa1022640f8901000e022426188af0fa102265c4881d120202245ed8ba9103e2ddc40e800708b2116c4758af710362d0413d8001047a0cc40f8892f104a274c05a8afd0aba02341208be681131d2440e87e3000e0e8c40f89010cda15443e58493114e02e42c284e5000210cc21684310dfe255c04481a90e720094520881a811323f447f808909ba11943e08659120a1db42398b048113207c00388fd0eb602443e880890cbd02e63f188150cda15443e5849300d616a42da848100be053408286e30f82048405187ce8157015400383a3103e19b42a884bd0ba2127c4b785ff118218143f58609017202ac0b8800e81572074249805f0bba02aa05cc50907c102ae40e87e30902017c34a87b50e621bfa050c17104ca19da019c81d000e207c14e80330e96019c40d403380aa00cc40f829d0172001c30581f7034e205433685510f962074249881b00ce08f41988315063e209405980b501760e845748221043e0f6c0e68a9301ae043405083f509ce02aa05dcc2f103902e640f800709861f44198881a815b14ac18840ab82ba2104052c59b0147114c2e74033800e207c14e803309861f44198881a8067207c14e80070746206c0338751132e19b42a887cb103a))) (q (q (ReplayFast.packedGroup 5 0x1f2c40d88150ada207c05388210f7e0e9410b87a680132d6c23b827880072084004800301ee206a004c81f0006001c004881b00aa159c05980b511ee09741354009800e205c40f829d0006002440d8b2300aa159c40e8751098602cc05a88f70aa219b444f85250fde205c3e58a1d005d0026003881f0006205440d8b2300aa159c40e80b3016a23dc01580c504b6000c40a8007005604441cc8c5d02e207840ac80af018e03541ef83f11241000e0018007103e08f440d40039042000c0038b231035000e00183a3000d000e001881b007e001a001c0070006002c00f881f02e2206c004824117ce0072004c81d103e001c40d80550ea20024001800b003e0a7419880530f7209f45a0898f0a1e268c01182bb14c6027455180851292021c1d3817116ee2ea44c184b1171200941208bdb17ce004440f881b001205c41208be7053a1be4003881d001600945c480550ea2000c00f833100a62924040827d1682263c28789a300460aec531809d154602144a48087074e2ddc5d484b1002e12bc014800f17322e6c475873902050046514801103e2018c007892f173623ac03a85090d120eec57089e50dee016c352400b902e207c0b8881b004e207c40d8b0d016a02cc00380550ea20a74198805316ee20745a0898f05760024531809d0a1e268c011808715460e9c0018983144e103400581f1102e19b413e8085129205c45d48b89048216dc5f3800f17322e6c39c873f002a00be40b87cb149215b41c5400b897e121400540039042000c1d1800680170eb417e40039042000c5f381710482206a001c8210006206c01f80068007207c0b8800b0006001c00e83eb06320a440db82d1061d007600e84c3161a206a00ec81d007a2ddc5d48007003a1ee401e853502e20a7437c800703da206c0138055102e0c545b88671040207d40dc8277075600bc4408b09008a00ea00ec01d14921d2c02a881a803b263c15d800914c602744d1850f0046021c55183a7093a2b54257821514261ee429a8bdb053a1cb40b88b3d10362d0400e8b1f03e228a4030892f011a2bf45ad83bb13ca05ac352869700b220f451e858f023d00f60b88c43127a0b441aa8357075100ee14d89ec8017000c00580071646206a017c81b06620b4c50b400b8016208200ec171004d002e003881d10361cb45bb87ed005e00fc4d1850f131e00240a08b4114c6285402b82bb013a008c043881512b60bfc58f800704fa1274341821503e2018440b8ba9003a017c4f28bdb0776002a017c81f02e2009e2a887cb06620a743f6824100a61c44013400380062082013c7cb0aa219b4470818c8007000c0038b231035) (ReplayFast.packedGroup 4 0x26c4497800915fa00ca002c7cb102d0006001800b000e029c0f18017102a04145988011074a003c14e80150f6e041c009817108e21e9400c8641003a008c1f687d70cfa206c5e880010eea231c06f8acd007205944d481eb12ca00142a4801e8003000c00b88150022005414e80a7074a002c0b8881b005a2f443db81070f9206ec31d81051662055400985110bf6180c55c84a70002017423d808b001a211404c86170e8226a2011c00302e200440098015053a005c05383a5001e1edc083881502aa041459887a50c7600740c2881b17a21dd41a6803914e9007e29e853f041e117c028401d8fde0f4c1f687710309003e001800b07d205c4008829d002e205437680a7002a10bc2db800f005a206a00bc0170006029c1d285eb0025005e0018bd11035005600887b7000628ec0538171102e157c1d28ba48027000c40e80a70fba206a008c003053a286c40d400780220e8c0034011853a02c4008881703fe11d408a881b135a025c4f3401180220a7405881710abe1afc61640118022092c40d401186660a74182400f82e2205c2af89310fe605ec33b863f002500360188149008d002e40f8821053a003440b800b1036207c3e58079006d002e40f88211036029c0b78821103e0a74522800b014e003440b855f10d630b2005c00d102e)) (q (ReplayFast.packedGroup 2 0x29c1d287b7002e205401a801500022ea43fb87f90016298c00389a30286027450a8211010e094c0aa8a77136627ec5148971076a1a0c60e810508ea07d4100829d02e21be40838bdb03c6206c5a080a917a226d43ee8b2b13521b6418b832516ee2ee4234801b08ba2cbc41f82a9183627f41f680210776) (ReplayFast.packedGroup 1 0x821103e00540088003014e0e943db8107000a004400180a7074a00543db81070f96000c053829d000200e440d40018006004c00786970022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40400600000800000a000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40400600000800000a000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40400600000800000a000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 157, 159, 183, 205, 206, 218, 226, 229, 231, 235, 242] 0x408a40400600000800000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
