import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1736df2a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19226444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10216d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c619c31823) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x79072)) (.fork (leaf 0x1e22c457831) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436869) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21e434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc53897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x154878)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x11718d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023f4768bd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1181dd)) (.fork (leaf 0x2022043f841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x152874)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x107131) (leaf 0x1ce39471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1722644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bf)) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235469895)) (.fork (leaf 0x1e61d439863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x185703604)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x10116f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee62a2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x15623445883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644b889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b7)) (leaf 0x202304588a1)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c6584b)) (.fork (leaf 0x102169) (leaf 0x121812))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15587a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x420740c815)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca31461845)) (.fork (leaf 0x10915f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153876)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xf21642a819) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1101c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61dc39863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x122894))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e23bc758cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x188f0a2ac)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10e1c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6604c)) (.fork (leaf 0x1622bc54831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x151872)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846e8d1)) (.fork (leaf 0x11e23445883) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10c16d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x117197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ee37c6b857)) (.fork (leaf 0x105175) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b3)) (leaf 0x118a2f)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x102139) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b44682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1816fb2a8)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1141d9)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e841) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a6ed2a4)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642a819) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde19c31847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1722844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235462895)) (.fork (leaf 0xf61dc39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1568fc)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc5588b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x5a034)) (.fork (leaf 0x1822c4578a9) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x18624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1b23542c855)) (.fork (leaf 0x1f22e45b839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e72a2)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e31c61847)) (.fork (leaf 0x101163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2bb)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12e25449883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a17b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234466891)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11519b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce31c53867)) (.fork (leaf 0x117195) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17def42a6)) (leaf 0x1161bd)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10ea1b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f879) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xba15426845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1578fe)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1181c5)) (.fork (leaf 0xe619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x72064)) (.fork (leaf 0x1822c457831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x173ee02a0)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0x1922a444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10a16d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be35c63857)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18ff1862e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a23344684d)) (.fork (leaf 0xd618c2582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x106605262))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1528f4)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xc21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c23827) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x1b22644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x63e)) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3a473867)) (.fork (leaf 0x13625c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(finish h)⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15687c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10416f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee15c1b817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4f01e)) (.fork (leaf 0x1622bc56831) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x176ee65ca)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459833) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b9)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c69893)) (.fork (leaf 0xf61d439863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1b43584b) (leaf 0x121892))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x10617b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1558fa)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c63867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x85)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220430841) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1538f6)) (leaf 0x10e1bd)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac2582b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f87d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15787e)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10f1c5)) (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1722d44c839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1518f2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x13623445883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61cc35863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be35c4b857)) (.fork (leaf 0x108175) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b5)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c69893)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1181d9)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043c861) (leaf 0x107607262))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10d1c7)) (.fork (leaf 0xde19c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1131e9)) (.fork (leaf 0x1b22844c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x16a2cc51833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3783f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1887092ac)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c16f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1776e75cc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b21e42c857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x104131) (leaf 0x1ce394718a3)) (.fork (leaf 0x15626c45883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2bd)) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13625449883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354648c5)) (.fork (leaf 0x10218428821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x87)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b839) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e6f52a6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x2022043f861) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x73066)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x116a2b)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf961378bd704d10f8e1ff83fb04a90f7e40a881717190f764818c3b120d0f5e58c8b8087ab289c514825087a7244c4868260878b186448988ee877b11cc2cb856c876326441d843b7874e0ea4124422b8456258c1d8c99504c10ebe18b8248875b1bf451486d8873f165c2cc87d8873704d409b825487332cdc59385748713166c2b6438790de2a045224385926224d412843838ada0e061d183a1049108ae5bd895f0456258a1bec57f0f690dde5b8844506e301f407b436d96e2111404080f686d30e641cb824886cf0dc41bb825486c3410c82942df85be39ea1afc2df1cf10d7616f8e7686b70b7c73a435985be39ca15cc2b91b1d0d5e15c8d8c86ab0ae46c54353857236221a8c2b91b0d0afe15f8d80869f0afc6bf434b857e35f21a4c2bf1af50d1e15f8d7885870b0c6b14345858635821a1c2c31abd0d061618d5c86770b0c6ad433585ce3402199c2e719fd0c761738cfc86170b9c67d4309858a337a16cc2d9199d0c1e16c8ccc85bb0b7466042e985ba32fa160ccb105d20b04651430585d2327a181cb6f112906165b6818482cf2da40b3409d96da0272041cb690105015e5b680568603270c62289c685ff224453742fd928a27ac4e042fb8d46202a17cc6cb0d9a2e3217bce8f11263a4216fce6f000239c216bc7e10fc61f943f38261125624b45c642d3945628b4128409b8d02026c5bb42c39aae0a6c6ac42bf9aea35dc0c1c7030e0a2ddc0c18b7e857b35945e08d66857736440d88d928573360c1538d84820b34ac082400b801634f469582bb00160b8c1738d3d057233c46808d13001634fc68d8d24857734145dd8d06857334ac6738bb119d1002e17b82bd05ce340c1718cf505be339416c8cd505ae0aec15f82c305a60ae40059051209e3192005c00b18e50ae615c8c8085a70b4c64542c38586326215fc2bf19510aee15d8cb885af0b5c66342bd85ce0b8c16282d905ba345c68c8d071a0233c46798ce919c2333c66082f905820af46508ca3193a32440988c8e85f332c465686b085ef346c69442e985d2323413d8c8e85d30af464842e799ee0a7467c42e3858a0b7c67142c585c60b9c16282c1057a32cc65a8cad1942328c64e8c91025e323a173c2dd19850b8e16c8cd085bf0b7c16e82d719890b7e16c8cd285bb32ec0018cbc85b333241448cca85af0aec1628cb685770afc15d8ca6857f0b0c15f8c9685870b4c1618c8885a70b4c16b904f209a318a16bc00b18e10b4e15c8c7e858b0aec1608ca485770afc15d8c94857f0b0c15f8c8685870b0c162904d20963182162c00b18dd0b0e15c8c7c85830aec15e8c9285770afc15d8c84857f0afc160904b2092317a160c00b18d90afe15c8c7a857b0aec64182bd057e411c8228c5a857f002c63442bd857231da15dc2bb057a41248238c5c857b002c63542bb98f20ae65b68c7480172da463340098012301400542b78012300c00542b38012300400542b180122ffc00542af80122fdc005400780122f6c0054005800a2e7400342a7800a2e6c003429d800a2e640034003800a2e5c003400180022e54001429b80022e4c001428980022e44001427b80022e3c001426196de2dac5c4425596da2da45c3425196d62dbc5c2424996d22db45c1424596c6002a121cb610015090657e800a8477281c00542359156001a119c8a9000d08c645380068457229400342299142001a10ec89d000d086e44d80068423215c001420b90aa000a102c84d000507fe423800a83fb1c5c00341e78e2a001a0f1c711000d076e387800683b31c3400341c98e16001a0dbc709000d069e3838006833f1b4c001419d8d2e001a0cdc695000d06663498006832f1a4400341958d1e001a0c9c68d000d06463458006831f1a24003418d8d0e001a0c5c65b0005062632c800282f7195400141798ca2000a0b9c64d000505b6325800682d3192400341658c8e001a0afc645000d0576321800682b7190400341598c7e001a0abc63d000d055631d8006828318e4003413f8c1a000a099c609000504c63038002825f1814001412d800e1804002412b800e17fc0024129800e17f40024123800e17ec002411d800e17e40024119800617dc0004113800617d40004111800617cc000410f800617c40004107800617bc0004103800617b400040f1801217ac00540ef801217a400540ed8012179400540eb8bae0022073c5ab0011038e2d4800881af150c00440d58a820022069c53f001102ee29d8008817314e400440b788de002205ac309000902ce183800481630c0c00240af86020012056c2fd000902ae17c800481530bdc00240a785860002052c2bf0001026615c800081230acc004408b85620022044c2af0011021e0ce800480f7066c0024077832e001203ac193000901ce0c8800480e3056c000406d82b20002035c157000101a605a800480cf02cc002406581620012031c0ad00090186055800480bf02a4002405d814e0012028c0a50009012e03a8000809301a4002404180ce001201cc063000900ae03080048053017c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa2403c40f581ea2dc207fc0ff16e103de07b8b7081f303e45b840fd81fa2dc2358c27b005912ae2558b7e896712cc5bf44b189622dfa257c4af16fd01be001806e856b0a6c36c4227844e2dda003c007056908b61168b768d5f291c5be46ad94922df2355ca4b16f91a5e15b8b648d2b2c645c0400980122d9a349cb1117011a463da8b748d1f29045be466d96362e0232ecb17170117665898b808adf15bc5c044bd8512197225bc0090bb10d0e25b84bd17150c7614d8797042e1b6437d8b7685bb2df456885d50b89030e1a180c31a9635346a18d411a362dc409e8d2b1a62347c16e8d050d4a341a061c31d1a5619b45b88d1b1a3e0b7468280c31a0d1a36147827086470c8c19482488d172dfc2cf8b7f03020dfa344c9c11882271a343cdc30ee63712223c44716f91a164f988af120d184613d88b30c661842341cae30d032ad46218aac8c7718ec657431d863a34d2307c60f202d19d630790148cdb0c7469b460b8c16336a303c60719d519ae5bd887113ba257a1bccee306f23b92334ce170fd23862332c77f0412098400282548cc339541498e528cb738947138e171c32382c5ec8e028cb33b8c48a8ee48caf1f4c5bb465596e203dc5da80f48a2f2bc428b8b7e8ca70bcc25945ff87a617fc130465181b21704138464f8cc619945bd8b71086e03da326c993131e2e32325c59f0449103e5bb867f081d192628e81a509d5191e392872b04a10a4e1498b77107d191613b82668c8709dc13386418442087c124463f8cfe1ada31ec7010ec112b639c873b04a112462568b7e86ff14942ed433384f61842184c7350e5e0942173c8b1158623ca171cb75164a1b8c3da42c596ee1be43f187d6858712445bb42bf927624dc12842bd958628642ef42b987fa0fe45c541059dc60dfc77240df938a31244e0400b857a18f415c82bf05b235cc16183330612002c16282e305ce354c6a08d551a0a346c0828d051a82335c06f8b70820b337c67981051a0e350c67486ae820b34046778cff1a2a34940828d3886130c246878d1b1a450cce68d83331a4a34ec0058d548c7b0aec6ce42bd9b5e36b431e82bd1b3d18f616c8d6f069e0d5c1a2c2bb1b350b661a2863d063a34ec16c83331a4d18f66a8831d1a6a34ac6a78d43177e350218ec2d91a36348a16ec2c11a150b6616083091a210b0618e863d0c7e0b6416e863b058118fe3058cdc8c7b181c676463b995618dc65646399cc2001c73146219d3a001474f461f9d56233c756461d9ede27f47b8461b96fa3fac5698fe88c1f2df480985d52021183681982b720690cd681d800920790cce1848d15066a181c1718cf086130ccc306860b061118363038cee8c17335c5ba8cd901022dc217bce9105ee2dfc17a8e8e844b08945bb46098866094445f89c08c0f339c04d8ce88c0b3b747788ef31dc63b9476b8beb1d9d180e5c08b250f122c62300c2ed06460b1a10dcb7d0452086c52045ff90d623ca2fec7e50fc60f4a2fdc909120608a431582608be7245c2f945f995b22afc55945f7956a311c55745f58f762dd22f9c91d04c117c65628ab28bdf22c45618ab28bdb3f1c25d8fc88bd71d940db816d04c117a65be8a47186e29222f3c193033a1ae22f2c95d16f506de3b081b70ec9178e41b86fb0ec117865c08b1118962c62117c22f16ed177e5578c27156d15ce2b98b808bbb1a8c41886b68bb70bcc25445d7942a285c12844c796fa001454884c68bab2cd45ba41ff847607fc1228b8c8ba7031406482488b9f121424182488b9b13bc2798b8a831f1aec0c786b68b97257c5bd45c594862df22dacfc7150a3f222d6c99d134209822d5caad14322df22d4cac3116e2aba2d3c2950b3b06841f2459989662f0c256459193ca27c45c6423f9c2e08fc70c4433929e10ca017c02f16e1161645a82508aff25342bf4583a032168c80d457f916a270a2b3c70116fd157e1e988ee8abb288c5108250883f1bec20f45599b92377a2aac9f31399154633987d88a9b3024360454b92ce2dea2a2c89115de1132246cb77106e19e43d1848c89132cf4244454394e630ec53b454188c623b229fc18d032a1af229ecffb05623ff229dcbd304cd14e645789c888033cd42008f368a4f098443589668a3f2cf45a284628a371c84559450d9e0e3c72285cf7d055e3dfa27bcae91571139e80e84e689e311cc2b644ed97de15d2274c7dd16ed0ace159902689cf0acc81244e394fe29f45c644db8e361bf420644cb917223aa240c8371062210c2408b76894f29d45bf422396ee088c5ba84a58fc61f7224fc87316f912362468b7689371e3436c44999212302c48342b3a0420acc81144978e0229ba248c837091910d656487210869123e46888db120512365a487010fa5122e45c89c489132d145c644878f461e841284481842e0992237c721157111b65bb87dd18621f52234c9f31389076e0cd81db04c1119e3b08c230ec5118e4878911171911864498b7e88a7222447f42379c2e08dc70c444d920230fc47f444790e22c8c521422b84562dea220c4af17c612c221acae911622ac2219c94d04a110a6564872115d222c455844258ae22e02210c313061a0922040c0810cd22dea1d7c31f075d107e28a85170ec1103e5bb8b4b0fa5103614d87950dbe1b62203c181095110165938b1287ef0a6c36f87250db1)) (q (ReplayFast.packedGroup 6 0x6ac124481b88b2030421745438a862dfa409c8ff120608742f548098c2e0cca23fca2f170211fc5128b7e900f1ccc5748aac90072dec3318b330e8d20060c8819b0d791d1e5bd88710e8d12965bb86f909491fde13083d3110a24223facb7d0d561ab443686e904c108c635682310b89138e4e889d909c51fce2fe83d30fe31ba438347ef941a283c12847ed90ca1bca394c80f0e52202a3f5c6730fca1f762748c210e091c9e50687268fb703343df47d995022a0c130447988f211cc5be87d7964a1762117cb77045a2ecc11747d58e522b1455c472790ce1c9a3e9c2cd058d1f4601880cb03461ac23e7c2f1058d01b6036806b0ad91f260f981f707c51f1623e847b0491072e0e58bc703991f0e0f981f704a9036606c8459085d1f0647288e70b891efe1468277034209c22ccc59916fd17562ea8b7c8f7b2e045918a130bb106fe01981bf0d611eee34d84bc8897112c4ee8b7a8f730cac19682488f6f286c50e82508e9b23344e0474b9e863d142008f291e163c523a3cb7b13a6172a3a2cb7101fe2eac07c474396e20514332c07f01f519867d08fb686bb3e447b2835c8c773cec7a746399e223caa310cf111e49187e7748efe8c373afc769460f9d7e3b62306c6390c3d172670e8e308b8f387471b45a59be2381a29acdf11c190d1e1a38dde85130a246dd45339b4636ea1acc2891b690d466d18db486970c2c3308eea86170bdc3108ed485ef0bdc185834b06b23a1217bc2f71d810c2e1a8830b0e9a39221a8c3510e9638ca1a8c3510e8e387a1a8c3510e8a38221a8c3510e8637ca1a8c3470c7637821a3c2bb06a2372a15dc289068e36da144c33b05763692016c00f001a09ec0278421005901e614480c500fa085403c449b8ef20804332446b8e5a283c14d86fd0dc6126a156cb5d10350aae15682aa82e30ab40b840a388d6028a02dc46b00b50cc6235833085b714d416d40598a6a0162050c5a5014114062e4853285471724151420f8b92083a264c5c70a010c162e384c8810b171c04242c1858234c4182861b1a910cee160833b0c1a34ca29ec53d0c1d1d4e3a9860e8f6b3f147ec47b39f863f623d8cfc31fad1ebe7cc8fae8f5b3e647d647ab9eb6181a3d4cf331e911e9e7988f488f473ccc7a347a19e623d1a3cbcf071e3d1e4e76f8ef48f033b8477a477d9dc23bda3bdc35b1d950b7e71e82de8eef38fc16f47759c2a38a23b9ce131c511d7e70a8e2a8ebb379c6fe400b8016375a3adc00b1ba90b063ad82c11a191d6e6848d20866b40ac19a4357a0520cd21a7d02b205d0d16814902e8187030c6df4307818636f2005c0c30016370216cc3071b4d030e3ad834506ae0d3c06182d91ae11d6e1838daa8eab0c1c6d44335a05a0cd2159d01f0565183e806860e8ceb402433a453d9fce14f23a9cfe50a79182e7f1860a8c3b3f8430546079eda181a1afcf6b06bd142e7b4850b0c3a3dda285c50b1f091986768862185ee3af21adce8d06b50d56745835486a73a1c1a9461f9d060d2a17bc3590c3e188474082f71d2518863108ea08c3f187c75742df9ca20b7a1a4ce4f06910d0672583408c73391c18543598e9a0d6431c8e450cc2395a31cc6391cc91d36717874b9c361d1e70287459bde1d0e6ee863b9b8e0d466d983478576368219dcd4706090aee30d82bb06a20d1c6b48d4506750aee15d8d948c3734bc306cd091a390ba664e82e886c3326c174433586c20cd43069038866b0cd4820436186c2186c30690368c370cd481f453d8a7a3fe430d8ff08a7b14f4801460b8c163fdc30d8fee8c1714f480046078c0e18747bd46078a163e221afc35f0c3a3de21afc50b1f0d0d761ae861d1ee90d762858f8286b70d6c1ae82f71d350d763108ea886b7187c75b435586aa0d6c17b8e9886b7188475343558c3e3ad21a9c35306aa0bdc74b43558c423a921a9c61f1d650d2e1a5835305ee3a521a9c6211d450d2e30f8eb085bf0b7c1a586611cbd0d2e31c8e6c86930d7c1a486611cb90d2631c8e6a86830d741a086611cb50d0631c8e6886170d6c18586611cb10c2e31c8e66860f0c1c1aa80c31ada0d2a183c2bb1b310c16182835306920d046b543058576365a174c30b0c0e182c18382e9060a18ea376c6ed16e911e623c8b7f14222df23a0ca1d0dc61e5415a4383970216541c1473d9702166c1c14727800222fc445885c8e4706bc322471b96fe165432946018002180238cc28900fa0e4403c4161853606d40be81608447085c11142a185260a821d2cb81074a0e2238bcb81164a286c58943ad85360eb21dec3bd17011c563bc82011a8635043648665028a2dc2032c3f117c60fca028c06500a20fba034c05d00d20fba389c3f5175e0fba388c9c3182a272a2bbc267179609aa2b8cb810aee2f5c2b844db9452136a2bac575170115b62b68b808e1f15dc5c044a989522dfa386c7db16ed1c2e3eb8b768e131ee45ba47078f6e2dd2382c7d916ed1c0e3ea8b7687930f245bd46f380022172158c2b115fd1bbe5228b7c8dc329c45bf46df94f22dfa36eca6f16fd1b6653b8b7e8ba30adc2e840fb81f62dc234cc29d0d311b5e4b28b7a8dab25845bd41858306061204ec09b01390b1e00082c68da7258c5bd46cd853605821e5c3cb16f50f361e68b7a87a30f445bd4471855e11c21e7c3cf16f51ad615387188d67) (q (ReplayFast.packedGroup 6 0xcea160ca3f14760b023aec00b0eb91d4e51e87528a7b28f429e460b947a182a30eca3d0c391ebe52087ae8f5b29043d6435f91ae0d7a303c8d71eba181a551ca411f292a7e5208f96953705fc3664a998d3a253c4e04a9785e20faa0dac1b50372092254ac26d177a09ba543c8630b9507060e081c3049129ee32d8deb1be91fee55d8ac117191fe63fd87f904c111c61b984711715118613b81af03990bd617a846081fb03f45cf80fa8da71b5461986d294f318d457788fe86372b8c5bf408181022dd218ac3150636092253bcb810f3e2d2c349495396f63c34200895294eb2ddc2cf8181044d29ce50587d90d5929c60dd8a6f851a09b2534cfd31faa16d47d98fba94c73f1c5018fc886eb09dc0d7826e86e70dcc1ba8b8a94c327ac4e64a5f9176274c4e14a5d8c46184c1994a598f121e445bb8219051a09ba1bcc3791dae3ae47614a57856619d42738a3894971c0c6148656915b22b445982508f171e2c5ba4a498fca19cc38545e18b821782523ca85098a2dfa522c6a50e89290e5618ab68eb7219c2e2400b947e1d6c00589231b61002e183800a94833e2c23f8f8c947f35945be86ed1acd28f65748ff294770ba45b848d796e2235a51cd031066928de34e8679097928be05f81ad133528ae0d78a298a2613aa4c1c9f31305289e350862f101128965b880c904ee00c407b4a198d0e367a508cb7f05e6281e28984a8940b06b44c9418996f6199c4d085e4808b06240bd86b6805f011401786b086ff0dfc5bf4a0395262a4413045298a5214545584a01887e11245c549ff837606f455749fb889e10ba4fbc9db086e1c424f8c69d0cf21b022d3c0bf0b4d27b648281b707a50146028806901fd27a604d867f07dd278e5a48a1f16392786128830913ad277e4fe89ef07e921064208b7c93af1a843178332937f14a428a8ab693730bac1fd8712936b350c09e8d4092d325a436c49b196fa21b447982350d1d0c7612886e306122dd412885d7063926be21b842e934f2df437489a590ca1712067c0cf019a270a4d1c2f308aa0fd24cfc69d0d4209421fbc2510aba1bfc1fb485b90b62dda4cdc04f132526665098b1c932f0f0c1df80fa932700c4358415782ae059435c499193b610dc4e4414f96e210fc0a780fa931f1af40aa86b6930f2df413087f510da08d4479498597022d2c32e485f96ee19cc42f498395d218d41848812930300bc02186b0918311544fe83d311821fda4bfc51509d525d60f681e909611fc65ba87e30fe125ce5ba87e30dd217d24b8cac908dd25be5698b7c92db2ba431a88fe92d70bbc16342cf96fa0b3c2e28ac2806b00d4358496984521b724b3c6c70d8a2e324b2c277035e09a244dc3d3113609824b1c4a909620bac03d825492c30f4c130886d11e5257e0f3876a86f70dec12a495d8b2e15e20c8c18d03222522450c28d114106460c8819b0d710f6e3b7826087b30f6c1ec8598831b06540c686b892b73eec7e7495996ea1f94333894892a73c544a5cf291e7d25265ba8707182e1c222a8cb7707a617f42a842c19a360b024a0c07f0f8524fe01f80f6926b197c383436180060f8a174c361007e0ba2498cec31dad010607d80f700d2010412a492d9f8e2a4c7e4492b81f6010407b49239b8607ec6e244119e6a104479b49219f4a3eea48fcdc30efe371248ecded1be9246e5838aac92330a5413446db8c8e1b6a48bcbe3095d16b679a85ad1e6d240633986b88333152c0cc85ca91fb0bc42544215864e0c8412442138426085412448f9850e09a247bc9031872241247ac62b120523c613b81a104d1239e6e187791b89238e73e849f1cfd235e7af844b1ec1234670b87f91c31111e5be8a1315861ba422348c9873603e236dc6db0569231e3808ae30c7a055c3b448c193fa0f7431548a38fc2228a452c8a516fd22ae4fe89030c6920fe5bb87e3107d22a643882e6914f020407b41459a8635040a2814b04a9229617885988a470a5c29184b691471f9c5c645eb9e5a3d0a08ec129023a05642f548a1837609923e8c0530fa1227e0ad81410d71220e1e982611106242244ec7e50e0d226e43688ee9133191c55748959f7e3f4a449c7530c3a0acc33a834509ce0d5a446c15902d21ae22d3c2770b4d220610b8b7710b2304c111487f9112219450a86f290fb1f94130487b830612a243cc297171521de19383210c8121d66fa8e0a90e723b461988ee90df18b4574890290d3198c25e48618c6a151242fc7e50e092176333896890b71f9433b870483c717140f186aa84d709945e4826a8c2b1854199485996ee1bd43f1870c90af1b0460886ba90ab2b0c429c8710a4f23ac0af88f284572dec11583b10cce149a428cb7d158628243f54223842e088c5bb484f96f621c459985ca909b19ec25e45098a1213aa425c7370c8909d613a828507c9088e37a822290932ddc380867f16a6195a423cb7b0cce1d1a0cbc691032e17d23f5cb7d0fb21fd2335c7eb16ed032e5bd8b330cd5031e06380cb0491211612887310665210e5bb870d0e0a1bd433983d290831ba4549868e907f1be4386446d89520fac0c1809b08d91f6e10b87da9077026c04986b690732af455b4835901e1c7638e880a90672dc401b814b01f1209604d810b0d6d208e28b851311fd05360a7814d17152086577863c8e631cc43968250903b) (ReplayFast.packedGroup 6 0x284c3f948e39c860a0472040c391c6030c5e88db88187030c6e84bd19b8637145e88db098033bec77c8393127a2dea5ffc68f18a217125fbc6c90d9e09825faca1316f92fbe33f898e97d702d405883ce86e32dc412480c706e10b9617282c697cf0bd417788fe880f2dfc2cb840697cb22ec30a4be3917228245718ac315711a7e0d9899a8d372df43778c350d5907e634d869f04a107d60fc81f517151246009800f16fe1f142cb817f09212f8655b8c2515592f7e2e181bb04e12f766cf85331b9a373c4918db106a12d3e06682770a7714ec1344009969e00225edcb490f122c944cc4bd996aa165436e4bd589de14225e9c6a5086627025e6c3090ec12f2e31a8bc097930a4c1468704978f2ba423743db95c60f6c390876c978b2dfc3808ae30db92f0e1c9893916f52f0641b863c977f3f3c30547f392721fca5dcc9fd13de0f8c032489984ce2ee413647f396461fca3bacac511311d7e3ba875f1c2e38647078e0317b238025dec5bf0b9e15b25d0cb7d164a17125cec39307161a2254fc9d3127227323f9cb810bb230c433647af82d2056435f47ad8fe62dd23d5c7ab0f5d181e30387ae86a7181c3d6434186820d4a183c3071ba1238e0618dd28f5f2a7c3d7435b953e3eaa1aac35511c60d6c7664b9986aa3b221afc3551d8d03767ac835e81b7036c06e428185022dc24b1c96316fd29260918b98944f175c5d04881802a2e72379c1130de50bfe10c888083570bfc5bf416382c606aa38fc71f144d046e5248b76804b046c012810d0e89266e05e899a922f2dfc0f481ed122e25d2455c455115521fe45b887e90971ccc42547db8b821f6a3ddc78f0cc61eea0dfc31f037d16065048b7c870f0e1c5be43f78baa16020d1c11907ed013602681a296bf11ec5af4b69862e11d455f478b928e1e2a589c94d16251ace7e38fc90bda1aca369c6d316f528160648a048ce31e1c32f867109791c9e49b872685ab127c5b482d48107020404145338eaa14ca5ddc293105a0f92332c66516e119f63c3867c9497292c5bb4505919a232c128417182e214125dac871158623aa18ec31d16e92ec6593865c975f2d2c32e4bad88ea11dc1244bab8f2217625d4c47316fd2e9e7ab835e974b18d43b04b9997322df20dcc1b91747014c3584ba184a20c2437d8785172d2e763e2896a930b26145c04b9b9056204a4c2c933164e1e244c240dd81ba09225ccc7d90dd21bba5cbc6e305692e563b887668ed705940aa876a918f0a4c4634b6b96d62df233ec6630cf92e4e22d842e87ef0444083878507ed2e462eb85de954f1eac3d641a3817a068c4c94aa385762a9c2ac89231b611f565048ae10fa929a679f850b95463d4c28543db8ee20f6a3cec82d10151e6e3ce879b04a128e6010801f028a2dc23dacb7d1f363e947e087b50ea60acc51c84e70cea29a430e4b8f918627cc4e04301970e0c044e98584965b2cb434b46f38bae219c379463b9dc62fac772435d8c760d725c3c93d170d2e2606f8b87871e2dea2c2c38f16f515d645d85848adf2e042b78bf10ae92e164f98b838c6a240a5bcc9f30d6d2dce0ea8ba303a52dbe3828c1d0e150bfe57082fe96db06a40d6824881fb03f45b84b6b8dd62b142e24b6796ee38043348e0b1c412d965bf8515095e2f8c59d433b96e2346c19d423f96fa2c943554237847e08dc5c540ad895202b425847698ede1bd43b44b6396ea1f8c4a44b619286251c128467d928e19f425e4b5f872e29ce166830d12d50d0e5be8b2514e504565b880bf022a1d1209dc1c3001a0c7c0198b50827304e409d834307352d763518b5a8cb7389c32d8e011c1509961368bb704c92d6e4a28b5993de1a225abc4750f9d2d4612485d30d611ace2608b8a81a3034435947f99c2e1fe470c420784ee073a101c203040e2e2a359c0930d652d3654f8fa896870bcc3894acd90222b3434b4b4196fe14542544b3b96fe145425844c389862a145bf4b398d521a9c1284b3793b6274c1e646ed96fa1bb43474b3585ea1c4a594c3f117be0fba1e5cb7b07a22eac1e5408181022dc258dc4f516352c7e501800304a92c6e01e81cc963305f4254417596fe05d4366807709212c5e44786f2962b2c9458e454593d61512589ca1b162322d43f64b0995c625c645c8970934b2df412887b713492c064ed89d307912bfe45a86f295fb0a4c3864afb94162d1c58e41ab82ea06ac3664af98dda2df2119c8f30a4e08cc130478b8d3a213210cc78b04322dda031c0f700c603e257bc5c3019a25921c4cb81042e0e22578c38b019a11544d742019b863714100820904a92bb60e68075039d2b5635d8c0f0d7d2b4e0c1870109212b3e31a86ba958f04e409d8b8a957f0e3417887d2948302d412a4835906220d251fc8c306b128f62df85d8936b06b40e6433b85820cec4da8d2a947718c440448d796fa219416e435993e61a8c4e04347854e0982174ca3f1b622dc41748d1b06b2156450c8346912728f444947ab91ae1eaa1aeca4111ae0d72285c8d70a151d5651f87548c1b238c30642f7947e238c51d82f71db10d4e471835286ab238c1aa477b91c61dea183ca3f060d0b6651f82d8851328ec51f8288818728fc061430b947e238c51d830a869728ec51f88e306963bfa554ca3b147e0d62553ca3f14760d1a15dca3f14760aea19dca3f1476)))) (q (q (ReplayFast.packedGroup 6 0x135c0f788f089af0334352886e870f0e1c4718b7489032aa45be4387975632dc5ba8217043232d45b88cad13a62dfc26f84d915ea32e445c84810e22133426f84d709ba086410b8b75106e19ac3808b7104ee2bd41ce86010c82102c4c9803115f218dc103863d0ec62aac1c3877899730334352886e996f2dc44e9827709be136413380cd0d4a21ba65acb7113a609dc26f84d916ee2d3c29d86a510dd187e30d861e90c7218c58b4cb3819a1a945c74cb1906e19aa657c39d0872036234bc8170d2d32b65bf8cad15ea1c845be8ac511862ae2656ca0916f931ae3c2878704a12eae5bf8b81143e31ac5d58b7498d72e0450f8c6b043210145ba4c6b96e22e0450f84df09b2191406689d30e2232b463585d8995b232c466895b16e92eae5c08b27175532ae45c8ab899530e7421c881a994f21c42f24ca59056202a651c29304c928666d88a1890df230c4f989c8823b047443741ab83562dfa48ec72f0df62472650cb810b2a1f3c64fc6410ad92aa642a885094332aa450c4bbf8f622d345df4c9d83062be4366423d847a0952647cac311622ae250cc55914321ed25dfcfbf1f4a3f4c7dd8bbf14ad2416091812b18e5172e43385ca845308a448247798ef21dfc1304c7396fe1f6436f8543110a1be413041ab96a606aa635cb2716e930ce6478260981309cc141826c979b0f4c619448196ee1c0445889f3090218d4226866b07ba222c1e98bcd180319e42524905920a30244844aa384e60a1413648f984e623e233ac3810c01139e33a84e691c72ccc5be47b598e631ac55145838b061ed2174cc6b18e60ba2449c5831125187e600861e85ef31cc63588e305ed1e5e60087968a1b3004286428998d60a22554cc6b15510aee63582ba858331ac160455998e615623aecc730eb9002e639800b1bce37fa159c5830565139e2c184e6993730047814c9998e6379264bcc731bc532566008f0499271ccc5618a13116213da648c4ad1571323e44287f7181224122a6c54d0d7926d61e988f690fb18c447f46f796fe1bdc54189b486971f8c43e430b98e63004635830b0c3e18ec1a54a578b0614f452b4c75984e0a7450146ef830628421c9c8c307251bb657c86ef18a61bb21c9cc75019a096c13186a507262df45098ac30e662ba455c4c8d92de073a645c3e316f531d65be8c7511720af23decb8112721ef260ac59f182932263718ba087272e042ca856d07262e3a643c635031e204a642c9f31907230c4e24c818c6a2ba43b246238c4618522e3c5a50b8e0d023efc9f30fbd31fe5c08b25175531f65628ab498f72b0c5098aae959f27cc5674729905a1e0c3944c7988ba12da63bc6790d0531d623b84750ba501ee03d807703a91fa60c78c428e1321c445d463b8c763b3a2c1c5830e122dfc80c8b552035160e2c18b768e1340642d0901a8d231cc4418880a847b1fa411e8b7683b71a440ed870898e7376410c8dda94f72ddc7018e0f14f523162e18722917f1704336481d969a3efa341c8bf118a094228dcac90a35183639986828b9306cc40e43918e422ad2117c5c90c1901e604a839100f101ce0398087045d31c6310835c97670fcc5d983f498df385c11c8e1898db0a3c0d78277017e16fc138433b867631ae68286a51a0d2c7e6fb8e0b163d31a64e982bf0e21242e4f9890a98cf0d7c76d4aff92862bfa45bc8b7117a0942632cb7d15861aaa631c3b307e931263c6878f04a11b565bd85e518921b52630caf9163522ee5bd89d30a951c7e45d871e98bf2b1c0a686ba987b2b8c5048ab296332dfc3e282f3163105863e28160936b129c61e86d890932ddc41b8848881700c44da4347881626741a34c5d96e204dc61d408d87fe02340324c5b8682388471a45638ad6158c1334c2d8bbe2b0c5be43f1871e0fc25f6c99f171d0fb61f58bed07d91a4e616869287e30f8c4dc83f1011a09521a0c8e306811836471860c8693238c1a4477791c61dda16fc8e305bd0c2e471830a8697238c1a54c5996fe2d245e24c5185e61262464cb7115da2322616cc2d0cd90d1e1a38254989b2ba41848ab898972b8455b49418f961f3435e43d187a20f341688940988f15ec2be81f4988b2dfc179871b00e612a2621c9f31025082601b8209040d310624f823f16e917462be85d0914316fc4504c3f96ee20dc3808673149530ee5b880370e8930e637d874087270e4c49e8b7a80c30fd403083ea986f16542d0869498670f7431687f6880b2e0449c840498632e044a28692985700f42304c298232044431a8bcc923b285c5cb465b9c4a196c334891c95fb09a429d8afc90e70f4c2ff861910e5309e2618a4704a92e564ed8439088a270c49c8b7a94e318b45ca48a194e22edc450479b96ee20ac3cd82510df613a2612c635106206da492cee3124a3b9258fce231bd616924abca47163d2556462863311fd1b864ab89550b891b765bf86dd18a21b823efc9d3115e272a1bdc8370e021f7a082cee31dca04141bd4c23933e094445d89c88ee318b43b88764983f020438348358f2220d258fc4c3163d30665bf8a070a26305e03984b2978318bc5e04a07940e2dfa60acb7f03022d02608c8b913a61c42605cabd15b62ae24adc7950f3209423b7cfa512b51b9637287e30ede1ad2603c99916f9301637d82b493c71e244f14c0396fe149420347f39702) (q (ReplayFast.packedGroup 6 0x1e5a52bcc951e35292664a8f18860f0c1c64c40c3818632621a4ce3b0691168e6e78c968b4316845bf8b550b462dda155c0bf055528de5de8b8093c314144f04a2f842e31b2507cc1516fd268e5b88037029603fa41ac6a3106926160958a488de7043c379432f919e0cba40cc2811031247649d8a368ddb283c65644418f0a2472016c0bd0059059e3768b7c82c711045bf413788ee058a02bc63700ad01be57c8166808f00dc09b81f7008e01ba4a5c4370195223e0c783d290d3274c53042ab84ee0aaa431cd431a82341c0a242e185c20b1a2c1cf431e52160a328caa71e86295a0d5c1ab0e662bd44618c5316f907be0f78b1e8bc3085c147865083572dfc04181ab03422dc413b8863051a1784146827703421f6c43483e48bc32e045a38a1f0bc23042431c08316ee218c4c28b7490d31a9437e486396fe020c5bb8b5316e209dc0d581a10cfe21a444785c1019a33c45dd82190cae1bfc4318b7f1442267a45fcb7d158621c42e248639172218c4cf488f93a622e4388486981062ddc5b881ab0cfe2dfc5a9827703422bd437e85c1019a33c45dd821916ea292c43486ff116e32f45be46fd93a627bc4e346d396ee1bfc3c2870a8bc32d3c54a82190bc104fe09f82508d0327bc59544878dfa1d020d5c08303562dc45bf8a1f15ea3044243868118222dfc5a386d28d032d3c39b86809093274c45c89ca890f2dfc5bb84870e0220dc39a862f0ec11b4e50f88bf164e2dd20d5cb7f01061b4c0d58a0916f91b4e45c89d30e2106ae5bf8b710da62ddc38081aa8da72e042e088b9019a085c4258d10890f2dfc5bb88490da6121a435ca0916f91b4e5bf8b53111e28845e2468d861a32fa29bcb7716a619fc41b8701149514c64a580dc8a5f31741f141d183a62e7c0e844c997ba325a24aceef1935106e5ba86e90d1e07f4383439996e200f413b80f886071704598408396fa020c57a873319f90aae5b6868c854b1ccc65241ef9a1e3882041c083170230b45be41ad85ea0c0a05cc367069900d618a803481430bac389408395ea345c2e0808311622dc45a7873715622b0c5be40839a2e17045b880cd010607bc478408399ee345c04188b101420bd411140a196ea33dc68b808301422dc45bb8af5017206b457a8d1516f906b65b88277019a22c42e0839d0b2a15c42ea81ad013e274c51b841b0846328413d8031144a094445383c7150d06b61ce85710baa0fac1fa809b07761b4c0d6422393e625b20d6c837044604261e98b848173033445885c110962ac45618b7c81432dc413b80cd0b820e742ca8af508fe125423d847d16fa2b0c4388b330bde171439b884b15f2190c1f28221017200c420580eb1a1214bc04485310a6e132415582a108b232bc1f584ff021210ec07c409f906e30a2042c45902420faa041c39d0b2a2bd417985250a4211544d1806107d6026c2e0839d0b2a2dd468c8b71019a09dc45c839910ee087c11087cf15e222040d68a2f0062340c04e809f0142021415280831a3e0a821cccb77106e15e41cc856d10960eec3c48a3710d62ab41698b070d42188c68e4d1f811603fa68ec34b0e09346645c8ce89a2f22e44e987109a2b22e466bca1314851c562ac87151b8927966a18d4119ae05124e7c2d31981024e22f8092933b23344658a2690d721ac4ce88ba889f113c5c549a1939e27944e546d38cce26843694d13852a09c2240cb7d16661202688cc3d16f932be18a8cae981f19ac41f826082cb303c162415582ca05543b14d0f8cd2380a686cac31a17282455a47159b3e1c5261ecac3187934266828b3316f9341e0028bf69a0b075457c85c49a0709941f280c90c81340604d84e899ef22e45bf8af5197a2df211ecb6d04cd08e611c823c910b2dfc54088850dbd06b60d481ad19ee2db267fc8c318a533f64618c5286b70d6c7df4b3188aa0c3c598427384e609c2656c785195933ee1848cf9911629e267bc381197d33d6000864299e7174c3224cf1819a1912677ced719b533a623f8ce89387274c45c89c298531bec6144ced87160ae41fa4229846a08a2517c327145d33ae15382548e2b15643da87151b8533a65218b7c99cf38e41a44ce585460a82671cfc7184e3f2254bc59504920e0454b4c2d9186284c6164ce19b9a325a629cab118a62ab25fac96f17ea2ad266fc4211101024e1d180928b072e9c79f8b4d0a16160a24dc49b1b8933765138a378cc628da440c3811102092266dceed1935336601e820699af0a9c5fb4cd585f21f62669c03f007a23aa51bc787146d024e04983ea8d6b1be454186e90fc61ad2668c5591bed10462ac85a4868f3cd479b841113420d1a667c5a5045d33367768c9b1e2902e605c80d303a5332e4388c64999318a43b14cc79b863714100829d0ef10d0671a8340998b15646fb8e0a94830fd40308a4094af2e9c3d88b4d1f7e3f4c30e8a56998725bc55a4cc1918630b265fc2ed058d32f65048a42912b1ec45a68895112532ee17a83ea997311fc2f78b7c996f3f1c63a8fc8996b0e845ab4cad8dfe2e5a5f2c1f904a218c41994bab96fa2ccc4284387870e2dfc3998be316f919d633a824893c72c9c4f1402d806600b2598c39d0872033421746258c4a2f92595c9d311722732554cb3116562e323ddc2510cf61eea471cb7d10e22b0c59985c4870f2dc426c838713a6) (ReplayFast.packedGroup 6 0x277421b808289bb3ae426e4ce988e633a2401cb7b1276200a21ec43d16e11fb644587ec99ff2e0421985d8986311cc5a04b4797022d1c6184cf787c60f2a596cb75164a1c1a4eac9d51659337627a8a2a916f0bd425446f3916e1bcc12840ff81fe3f422e4c5c909ea13aa66bc59505e6024c1914929914624a416b4cd595a2137a65cc597084932d65c08b23196921a645788688c972ddc0c0864a996b1edc2ec454191621502394c6a30e5132be41d8718995b14343d043b788720edc13f4c9b834a1f0c0f84c918d3e092263bc92f0f7521e614288788c9b207c3264c458cfe2dda579c6bb031e2bca5d7cb810f3e2eba617c1bb0b8613aa260c4c109762e2a5d8cb810f222ec2328cec30c0a3b74524877d1e5a1e5c3d48650985327cc34180de8cfb1a9c33e47bb93de1a8c34442338aea08ca36bc22b07621b5a1c2c3850f75308e0f386ae982b2dfc2ca8c4497f305dc0f84bdf8e061c2c6178b76978b0dbc457891511e52e4e4c7880114052d9e52e82508fab230c3ea4af796fe16545084af394fa29fc66a4ab78b2631e24d3c4f50c9118fe416863e80272dfc2ca801291e31154217445b80aa116c48a836e90332b0c5048c908a6b37ac6fa853516e91f7671083488ddb11fc55644a78dbe308425343a986be0ea220fc03d087203e20d5c7dd16ed009657a841f0356145401288c318a62df2156c2ad103106ae5b88b7d16fe28245bb81ab12762dd401286ed0a0a0afc49b8b33133e18c4199803f1a1a22fc2668af908c11ac619686b091d73bc43cb43879162335a0d5c38703550096012893b126e0c223f4c0cd11e100965bb802516f9137e43888ea883f107c5bf8af316ee137c5e5461f817e259226fc7e90e6a1cbc15f44dd9d9e196430f44d9933a314a20fc7e909be107c49d89370e622bd426c88c318a62df220fcb770fd2137c57a893712761cc44d38b71126e24ec3988939127a20ac26e841e934f33f45be45e390561a8c31a85e318520aa220fcbf9194209ec20f8a048b5732e42b644df8fd22bd449b893b11860c2426f8bf90b55137e4d387e9126e24ec1848af509be16fc67f8b7c89bf2ddc3f489a716e2137c57a8b7d126e24ec1848cfe89bf24ec49b8309127224f413b84dd09be2d5c6508d0304f62814149841f857e18dc20f49a78fd224e45c045839f36292479687a7154e160a4cacdf516cd1dde1908776804b00943f948bb956e2ac439a82d28fd31fa45bb87f316f9218631a8b78909f1b2434c47158ce613a219acd2b0e290ace1598334904722e4558420d80061dfc10646818d461a0228bc6410a2d1ac619586b08fef0cac216864117bd1fa60128b7c8dc32ddc415878300b51ac63208cf08ceb19e435b419993f22182041c1990466152a012c083004a14541c345558d461552330c3d30fee18ac1ee40dd9e7e037228bc0bf1789135e5658a7d0d550aa641889f30fd109fe0608b92821b06bc5a740eb97323b6a012c02516e2274c0418661115e03ac35189f3139903ae0d782770a762d3c63b4025804a274c45786a313e62732065c27f0ba1016e5bb86f50fc63052012c02516ea2dc40418661070e06bc6788221043e1ee457b80eb019a09dc2898cb50c8600c4358810d0196022c01582a100ae016c1544025810600941c341cd8b9e19d2086c0310d6204340654025810606bc04188af0a2e326c04184dd16ee2dd45b88277010622bc59989d310e2198426b8c230002340c14981cd12de13d40128cd311e6243431a89f3104627241088a45134e2fdc48083d2839b308c5b88277115e2dd459989d310e22b0c50a8cd3039a2be42e244d781062ddc5ba8b7104ee22bc4e988710cc222ec401884f099a2b0c26b8cd3142a073457c86e091ef00c454b485d932a2172316c3d3110618b447b4c2396ea2ddc4e9844113e62474611402596e209dc330808310e232d4681896f115e274c66988990442087c320802516a1135e513827b196a135c3214ca593ea0022609cc1309d1326e561873313862ae435486a70bad1fbe3f78b1104a12f665bb85a117b20bd432b8c9981360fca64bc6e30d3531de3528c76992b1b8c2e24c7793e6272229ac53503dd31b64b987f10502020432a463d8e620944319882b0c7925a6576825486af1c044b44345868a0d5a598cb7f0e022cc2614cc7716f130562748c1310b130365b3834097bb350c5fb8d40978b09dc0d08d12977b0b041a843a99db608f67788a4881b70e9c1d480db047924961ce892494df0684537408381062bd439988b918a5290e01e843901ed020e330808316e22bd45de8bc516ea2d3c5bb88b918a6290c39a8a1519b92f1639b88b118a52ef64e988b913d6272a5cfcbf7069618ac35c4b1986961c1a0a6cd43029a3502492c5950ad91fe666d8495124a186c3fc822e8cc3136458c40ff9f361982065c0ff01f21d1404080ca96ab1a9c59c873118712cc65bf8b5311221b72595cf2f1e852c7e307865919b522ee4e988bb0daf303436b4b198b82020c4f588c31396274a24dc49b1b852a565b683e4950f3f1c4ab8fc894c32d2c4cc496b9b861de46e245839e2a160a3bbc3a712d50f465bd844507a1004e009800f1631058610f801302c104ee008800f02750d563bb835485bf0b7c1aa477b8eee1dea1a7c2df0ef50ace159834e868b0acc1a24797992a))) (q (ReplayFast.packedGroup 6 0x352612a87c3006e081a0e4c1c90be9195601b865486af0d5c5bf4053843e08840e6832300a628120b4c18f0d7605a41304d219a42073a47ec8fd16fd34ee31d8cda98cb11e45bf465196f63c342008650959f267c2ba89c48cab2dc407a865502962b3a367cc2718c91b2636486cf113517962f3818d0bc9348e4fc863e9a272dfc28984730e3513c62ca84f099ab1a8c4f9818e961b18d42f3470389d22c3438146178c2e335265ccb81141631fa651ccb91946292a2a2c637009e1512619c0c306761d523cfc66b107e15446194227819200cc4c540678cfe27bc41686a30d79017602e8067044d1e763cf879c956f16dc55b4d118e422b8c55a44a7894e2dfa4cac21716ea37ac4ca460194261802686c1a119b122165bf8ae111090fbe17583fb07dd09a6149882b04d1159e5bb85a10b2a159c5254c4f989e2e02514c4f5145133b62d08b4b09d932ee4ec89d1114532d65b087d099170d2c5ba4a29862228a22e3cb771c0219a42e346a78d521a9c3db8b55129a31fa628c595071e26e22ecc38f0bb1313e3db8601964a1802622c437073530c656c8ae51145304e28b832d865a0132581c5d516061c3a39dcad10e752f3e5e78b809813060c2744c0789ea0ebc4ee4649864619225fac91307b92fce2ea869a979f11cc2df832b065a190438446db852a0e3c2df84590db626ba5b7cb81127232d247ac91311e9071e5bd8ac3007e0a7403f8d49079e1ba40e34b4d8c6a305c59bc2f508992cb64e984de91270bd4628423196fa1bac562823090d72dc413b80fa89ef230c27b462792de21ac55c46138c26189c19947a99e2a3cbc3d48aa70f622d344494b1785260a3462286b6953f287c5708aac8e771cec5be438b871626ba530cb811426180a526c5d5180d290e0c181810cad0f2607280e9079128361ca8d1087372dc41cd8d2304a916e62dc8457096d19be32f866f097927760d2897e934f007c00c8bc31272322c5944845825a04ac5ee46e78dce2a4c526480984a218bc4224307860e370c06182d91b3e2f3c6e244ff92de13fa3fbc43913b90ede2ba880885a722c4169430f861e0eda36bc6d716f51b6e19687f68223044436d498b80222cda06dcbf301b5106e20d8b7c924b251453048699a762df241ccc3116fd1fb650687ec87232ba41c84801864a344a3e8ca0d162d1dde4978868883f107c5b844498622269a065c44901951c365218b7089af135c5be4709924a2e0234fc4f517e91a563848b7a8a5b2bd429644ed970213b42b6460197021a5462785d88b232dbc5bb43ad8e5a0eb2227cb7718261c32216c3a10c010c9e19387d088570ca434f442788f61dda0b0c00f02c1107610b8c08877b113c6764201803a006410042ab8046007c10042138e4217c2053cad71071029605280a7095107064528248826f00fc07b410d95c2323a04ac8010a7e2cb2032cb71021a20c43518d51064a27cc31a8065012a04344678d5113e61a8c54f8b7b065a0cac109842b16e201e41554065831e2b3c2ee8095119e2a7c5bd832d0656084c211841d0856109c21680790f72070413b8271051a2dd43c889f30d462a7c5bd86351a1a20c44198743077a25144a6894f0e62204c5778b7f00ca04dc1f143bd877a2bd45778b7f0b3e11e40bf81371a390ef6084844d054e0bd44c583e3176504366a8810d16e102566a8832d0656084c19284230856109c4678b8107120ef42cd85cf16fe02544f98199197629e2231c4630b220f726a8c8cf084e10ac6a88b7d1aa7284c69a4d5187120af45be4d4f942631fa6a6cb7d14162c943f54c9d8d5a327436c4b0d84321684586856c833f263c130410d8b86043209fc19f027d352e3c88b250d29349e5b8803d1a4d2e7e5fb86b88abf1f8c5cf41c7893e157a0e2c1c7038a03da6a4c3cd079e17545be849f158617126a3c1350cc926d657489b48db71bc436d42e585960b92340c92f0d0135165708a0917c1350e3518d4193e6037a494c929156134fe1ff83cc81a301f40684d3d8d6e04f43614ca589ea336262ac9fd08aa1a225d7cb8114ef25145d78c5514ed2bae4168aeb194934ee3758b250d592d367e98fbf169a2e9c2008f429a732dec1c682cd079d34de0fc8ad49a6b2b0c2ef4d3399c21a1c2644109915e0422698c483090a15a46794c17982e12a2697c5070a222b1a58bc865162d34b65c0878916920f5a3d2cae3143e25c21d6c7a5075907be0f78b7485a70b4c5648bc688a727ac2294b158f222c52694c92b07c5349e5b88aed1a4d1cee3758ba08e7328fc39c873b0865349e1cd87449a4b2dc40f987c30736348e03f80fc9a431f241e84c918646324268fc43317b53476056825483a72be437581d28c231aa4308812f138a23744814afb964a251457d4cb996ee20b45254c5799722e02265c8711586132a494cc57155d21ce4578872924f2e042ca87c50ae10b5e494892705ad1806241860098fb2dc4222806284d7174c13582211529167613b859c966f06d45d14a7b917227145b8807f166d196e6fa8a7b1c22196a54ac27715292cc65bf8aef1661318e4f588c3112223fa0d8c1b118f90eae1d58c62901309444cf88089a330e3417887129a2f0bcc0304ccb99962df2689c8cf18f501de0bb81d100ee12aa688c43704fd343e5628aae9a1b026c04b85dc9a0f07dc01b8d0493bb) (q (ReplayFast.packedGroup 6 0x11fc30681b313262dc208fc34106761322027c637024a047c4f9804f0a8a0fac5778b3685ef233c23f82f709ca28a2276c21716ed124623f88c3067613243208341090611ec5148b7e86d30da40898574868338b44ca8340886b088c574821d170902be31b827b174627cc53c888b06d102a605480af07e90eee6dc8ce086d307e433a8250869326541a443638d562df218dc47f155e2ae4239831a86ab2dd46f58535042e171a17bce2d0682265419d84c885d32dec15c83ca855b20ac38e4289927a0e743884283842e29ba0b9c947109a02040b989ef05020a0c4ed88af13990a0e5b88d3d01f509f650f860c84bf0a0c1488b8a84a72ffc5be414785720f8c13e8147187509163b287cb0ecd08de5bd892f0a95004e5bf8525002508b657488c3156107be4ce8b90835b183c3fc418b906e19fc381417b95d233f20bac8370cfe292a082c1cd1fb503d67078e2481cf2e042ca838f0ae102ee2eb8d0e80e722e469a405f80be2dfc17980ba80bf017c5c08073043e2dc406686a516fe031406487c5176e02fc2ca84ed04be039c1c78b8081cf2e045bf87c5043e05d42b8883716e2218464289e913b60ee432a83e281772e04039821f16e22dfc06280c91186088c2ca838f124e28dc2ea8b7d1966082c0bd40918dea1b9202fcdeb16ea2e04039821f1a360cec3aa8b71017e34ac5bf80c501921f147168b771c06165c526849102fe094c2d885b7095208b405d80e7029a0a246998df51c1606b4601805f03160d0202fcdeb17020e3c5c0807316ee12445bf8b71018a03243e2859702fe12a405d8a4d0b6e087c129822d01ce16c405f80cd0d4a089412f817500be38b46198df91a360cec3aa8d2b029a0a24699865b19ce2e64005875f06aa04143c08e03180628642d289f31b622bd42df900716fa02444618cb318a6250c07a4091829a3f6c7a58e2d1e4226342008b8b046e02441178dc31d8a18143cb81ef1d8a38b466d82f7086a367a0f7c5831e1a037c45c41ad97022dfc5b880c501921f1452685bf00e6087c06686a5118627cc6598b890446315c1058b7d0baa05ea07ac947061101ce5b880cd0d4a346c19d8755017e34ac7a58b7f1702031406487c51866002c8038e2d06d2174c000807316e2174c00080c917020da435280bf16fe03143e28bb7035a026c33f8679152e27f42ca892705e227a45918b7d16ea0ee41d987cf133a110451389e10c5e00fc56a80f502960f8c1538c1717ee2bd41b18955043a2e0a0d6c83710c101ce5bb8e03042e165c62b8a4d16fa28dc2ea857d04a616dc7ed8b751bd637e43af817b14e60bbc6018eb91b620d3c6dc8d331bea196c7058ce706be062c1a081ad13de277c1dd8072835b002c6fc875f069e0cec3aa8b77180636c46dc8d330cb6339c1af8b7d117234d450b8fdb1a563d2c06f868900e62d8439a8ae918a501ce7868ec31dba1df430287971f362df47018b771f662dfc790898d080219447e3892d0bda160c0398863046e2c7c50c8cce83170cec3aa8db11b7234cc5b88e2103de2344637886305d105ee5b880cd0d4a02fc57488c30c6a27cc6598c8518a62e0c47f872106120874022817b031605e44a388290d7e1ebc0d681db112e09141564a3596ea21b451a8b1896472e042ca8927076a27a253bcecf0cb233ba3fccd3b0ff129365c082171559271e05f8ad4934f2ba45d2498d88a20fe45d9481f903e202a2bfc9db138e15fc4a78ace92bb02d44f448cb811e269a443c8b909c62712253c7d9094d206645c8cbc8fa722e440c473d96fa2c8c66546f7958632aa36cc73316fa2f8c5bf839316e113c62788b808d5f2e042ca84ec87632e041c48bf109d90e1617687d2833718ac5fa406796ea2dc406689ef0d4a0ec44e088cd11962df40cd8b7f0192019c5bb86af04c6096c6248afb070a2dc40668b7d03362dfc4f786a50762270446588cd18922bec5048c7f00ce2ddc357826304b6166c276438596f60e1414d873c8763019c5bb86af04c6096c4a283a486f7188c428419b87262dc201dc03b03ee073a033c067017e2dc2033c19b16f624bc5a386f70d4a20b433f89ef131e0ec436c8b53131a221c033837a8db32dc41c98b7e8337066c1c98b7083372df45bf8a0916fe2b8c12d82630d5e33b40cd8b7f0e021b620cdcb7f0336096c13186af19da2d1c37b8b7d0d4a2a044ae80bf16e12576416867f0e0a019e33f882d00cd24260ac890883372d1c5be819b12ba2dfc57d8b7492bb066c12d82630d5e33b45a38b7d128a29dc526838f12b904a6096812910a1066e12d82630d5e2e042cd84ec80cf019c4f7819b033d2d1e3c18b748def2df437b839316e11bde5bf8a090ded2ab65c0859709d90b8616582e08def1bdc5bf480784a215d465a478f90da098225bc52b096d1e3646188068d5f2dd423f8aad0f221e343c78b81168e1abc23e847b0ba62dc2357cb7f0a0a28a2355c6ab18361aba5a3caad0f222e0424284830ba62dc2556cb7116fa03240628aad0c021f145bf8733158f22e45618928955b173c23f8b81168e251463246018c022e0237bcae30ded2a7e4618a9e94531ccc5718aac855318d41544469915e11a225fc8c31a850cce4668332839311cc5144139827212e425f8ac6812f026c04b88310d4621820d3c1a70391316617a82f318b134fe5bd807f1a7d) (ReplayFast.packedGroup 6 0x1d52160c2c10a650e0e5d983828d8728cc51a457f886e15fa353c1a11a9106ce3538b80823304640d94279945a09e20fcc1f910111ac65f486b083fb07f45bd455d8aba2dfa231c32508c51afe49c89e28d572b8468540398d3a00e2349c94511951a1e6a58b808ceb351c5b8466f965e2b3232bc73b16f90436504810c86270a5458b42278626089a2b3c59b0acd044608c81108cab353c5c046518d262e02221c2930136048436040d188860342326cb610f7518f645a89430fa118b64e8848a8c372ba45c243518ebe0d4205cc06300920b4405c43a784ee0e9a308cce705bd0d461a882de8c1b1ccc0bd460595b22ae21c6c2c10ea904d623989dc81eb2ddc700866901e9040609a807f02010e161c6838487b718a41ed45f18a0a2ae22edcaf50a2a1d820b2c1650f3d17465708cbc896f09dc386446596e2112c07d429f853e119425b45c796fa2b0c5d0459791de23b424f8b008b072bbc31e43a592720e922b9c9d9138907f65998ca683b307640fe84e88acb2dec1c78cf685a30b4427a8968887f10fc5c0455d8b2a176a2accc9f170115565be8b25141635341308c351309152e3c1880d103d151648488fe8a7722bc316417582ea2dda100cdc31b8a08043bf8cb68a73078c0414535915e25343f6452f970e2f0c5c045298b7e11cc2bc449599b6125431d861a8a3b127c12d44fb8d3a19e443044ed941217c2158ca7d0561105e568889a8827105c20981f489ab27cc29c44cf863216f427544c991a6237c48144b383061c04253cba915ed12465bf8bad1421118e2e18af088b71dc460e8a7088a72e044998bb0887f11cc55644359186312a213c5d3082b0924191803113150fee380876c809b20dc31a804d10422a5c5bf404d8c6a20dc02643f194262df21ddc735119a275a1d3c1af0a750e6e32085bf0e450e0e1f987130136168432b42239186088a1b4c8c308690d566d8868707750d4632d8ce6866b129c5bf430196ee113c417864c85ef27cc54c4039929e19ba014c0290072073a173c5d5164a15ba172ca190b490b2e2d0857284ff005c0088b8108f60e0a13cc72f1955096e6448b7c84b31ccc5f1414594162c52068c2790b6213ec2e840b1871e092432080d080a71df43c0863b1db5008e2ca83f0802b2dd401180151a560b04264834115d21ccc67e8b7c8047005469582c109920d546cf8053004613b2029cdb106a2346c19a4023802a34ac16084c906aa0d045b880231b3e05143998d1b0f6a2df45f1851d00a61c6c60a80b0828b008c46180151a560b0426483410d460d544188b711b3e0864430863513e61ccc1528223086a2ba468d8217101a204417a8b850f6a05a44f286f510b21db42d0824104b62dec4e9828904b22bac13f40b18162051213fcb3f08c5096e1c783fb13d109665bf85150b2a257425942479bd6196a00ac015067613241a08b7f0e6607965f18b7c803b2dec165801c836727cc445868311fd062e33c855c82e72bbc5e54015802a0cec26482590681047e19d8350809b19fc4fc86c2802b0cec264834106aa367c00a8db106a215645ba84ed15d2008c0d98341040213b4155804d043218d408f804d03160d0208fc09f048e2dc412d899b0c82000417781730b2a117c08f41b393e618d4415891f04321ccc461809f134e088c21a8b9b048e2f2c10b825b03060bd4663834b0ce60e7c2548ad3016200945bd8c5108a605ce5b886a3054a230c4f98635105619fc0b98d3d13c200fc3a280f916f6276c49785548317233c39982210646314c5be411f90561ccc3b08b7115a6266c1c08a40809b003c00b8640802b13241a08219042e047c5ba873304b6088410f8015119e2ba4011804d0646314c5be404d96ee20ac5b886a304ee1ccc4678b85044618d44f98c83097e17f4026873315d21842026c9db091e2dec421804d104614a46a38c510b4229ac26a8b4d1a91047e2648ae906820054399821f04421ee467e8b7c809b2e0c5bb882b0bfa210c31a844d0cfe2224370897b0f3619bc316401589922dc41a0821716ee20ac57480230432013432081b30c6a005435189f3115e2f9c2268b83121e244439982a516ea0974123825b0bfa203440888430b421224535859903ca0e9c3878b7d18a62b0c28a8b41169a060c0c5811e83cb168425f8301147e2dec163870f12f60ed468c40158e66005c00a825d180e33f45be41b389922dc40268641002e0d040d98b5f0d4627cc4618b7b04ba0c3c06f41b3804613241a08b71009a1904177852503660e9c213845b093e170413f89db05ce2df20d9c52500aa27cc3518c83097e091c127825b0602276c5bd82e518ba34945fc839a824b2dec03f8415087e0f3a08fc5d516fa2dd4389852f16f6274c4388853108206242ff40af93ce228a027c0e716f5008e011834106761322011c02316fe11cc23f878c80472dd40278d2b058213241a0883106aa124423f8219042e096c5bb866b023e00440068b6d16e211fc05784cf140a18dc5b880311a560b0413d847f1b3e25bc5be80bd08d625ac2ac8351004636c208fc11f119e1394514411f96e200440068b6d0062081c69582c11b3e28140f28db106a2346c19a40af95c61ccc661402393e60da4057401d8046007467b8b7a817b2df44368a8106c5013e248804f017a2dc2027c11f0aca155c248804f05ee))))) (q (q (q (ReplayFast.packedGroup 6 0x253409c80ad0ff62df412582630b7e2e043e98b7f0a2a2ddc2e187910d460bec45789f308d22dc426282f7173a0d644a68139105a060c38a814b092601a44ab81f1020e18c45bc8d3713d220cc1f1414b96fe05f45bb882d0ff6170c4f9826304ba16fc5be88a502b2052a056c0ad0476041c31881f51a6d08ee360860883eb20cc34341f1964a1d7c304406980d219920acc27b0c6232bc124414b96ee27cc11d413996fe317433a89b904aa1b040fc8c1711ba224a060c7fb0b8622bc5b885bf17021e445be86a305f62ddc3e98b7f0a2a2c9413185b30b76097412b824b037627cc1ac84c505ee2e744a680c1029616842c78c370cba28743188d37106604e4351882d16f2026c4578359129a27cc5ce82f305c20f8c1f9845106d607d40f8414b8fa62ddc3fd85c30b7e2e043c88b7d0d460bec5b888af04c60bdc4f98b9d06b22534060882d16fe0bcc1258a11183216640c1880b0e2a20343ff874117ca10cc311803f025e05643a2814b1a6d04e60bb816303f200fc03d40c196fe0bcc3fd85bf1702098c2d985bb04962df422f8c5d0d8207e401f87450272042c5b280c107e50b8641686a302fa290c04d871917721054191857f1a6e0b84343c74304a9056641682f307c629044f48159160a290a311c5c3130a14fc2df8b81164a1e4451e8687086612243118acb0fe9202e5bb882d0b7e2e043c8880b10e6286c39848738b7e2e043c88b25147a253439847d38ff616fc5c08b7d197225344a787d290c7334c07b41d1959207423efc3ff12ad1d7e3db8c96898b276c21b846887533ae4767865907510fe61e98684808f2454023429f873a24f43ef41d193a621ca050cec314ed02367e38fc9125a1314431406b9a56346c15d4055970206945be8ac308e6165402a842b08be0a7c049806b08be01545be82f308e6165428a89d310e22f1466b817d002612d4504899480d72dec357838f01963144046887d168602842bd83f9076a07340be806b03a21d7a4caca8506c5236e46a88db06c514e65be880316f621c459989d31586175c44b8538851730346f58df483a3074414585cc819713cc065498b94d22efa4c2c9e713a2271231dcf210c751db64fe845501bd16a650a85a88e970f8c4fe8a7a8c771d2c31d8f2c8ec33c843d387a11e5a100478588b486af2b8c1ab463b8ec218ec3b640c182ee0f8a010c021003e00645b880c1188925ee1ce838f097e2dea4a0c73315d2314a3fdcb7d0e6605ea11ececf01d608f2047c08f07fe2ca239cc8c3134117666a98b7c8a6714bc2ec42ab9c1614cc1558cd08cdf3234682462d96f600f4690460593ce18b211ec23d0cb10bee5c08b7b100624e452f8b6e84772e0459287910cba2d1459e86a3105a19545098739190a230c21982fb0a961d044a0823b03fe1fec302441397021e4430043d188260f4220ccb7b1e1a100463843cd96f607d462387c300fe10641e6453f93b219ba1a4c53f0e0d091e0618247069125ce1c783e316511c563f28714912b2e9c803889492d311cc603495d96be1ed2408c811158227524aacd1b16e20aec02d886285632b5c55d82b085570aac43147bf87261efa499c9e9131d07c628a81a503e1133e28a8473099d1f4e57087d2924b274c11b470596ee1e0c33b87e50e091e3e2ea825312e6065c3c7458d8b1a15e2479cb6111e505663518c54828305640a047f594061fd2381c6730e05247e63a84b0899f06942674919806a1f120d6c22f035901b60368160921f0054761490996ee2d243cf40c7886e031c19288f091e719c41284495892a3c523d7cdb90f5d234e10b80670f7d048e091812b0fd5069e0d3819704c1234633c81aa919f1e4457d48cb99b61db245ecb2512490de60758378916b3b0c3e5c7550f951ea65bd8f0d0f51225e5be8b3312760afc2eb8c9490fb2e042ca84730e1d215e1d784ea8cbb2e04343865d129e1eda3b8c93916390de611e83790ee108ae497822a909b2b84631482f8d4610dc4ed8c849053162c2bd8570904303d46f6865a8e773b0c39d404f8baa2ccc592804e903f2044406851e8c1f3b143074141828223ba24bcb49092d202657781130c6a0462257cb7f09562fec257469795a22cbc4ec869680132b7c00447f9817e246225bc4b716e11fb62d284111472126a3ebc7d71701133e27a84ce8fa3165468b47cf91d618ec3b3435586760d546cf475d9b621d723e5c23d0ee218ee31d8ed68f6b089c12442678502203c133402f838600ba3abc9390a5e13c2382c7050eae2f7a396c6eb16f91b063968c388b471b0442b8c9886770cec67085a317a2047a3d7c92319c110264f389d11399100e491841085df11d41778a0680eb329403a8b1a81431f0c05087c3080610240fa40938b2a0bcc049468382061a0c43e479b93a6214a3cbcb810b7e29323c6c9fd13d6008a3c0c87113a623ca3bec9eb128e270229dc9eb0a751d7e28a8c9a85531a8c15442c1858233842d18bd117791d761c68db90b460d546cf8bbc86a31d741a846118dca030c3af80f50c210dee45e837a828f051c5b847719de629223b6cef314ad1d9e77987968ec33bc452b40539732014a3aacb991db90d7e1af80528e770d7c76e4307860e37e238ec3071bf5002e183800a8187030c6fd46e58186002a2d2c7b50b4914ce3da8df686770cec29946e18676) (q (ReplayFast.packedGroup 6 0xb8e2ea8c1e8293338c0a486b285c327e44b6888906390b66327878a855b27e43508631062502ee32380ba853f1a743be4271933e2d9a131c439062a10ba12ec71f0639095e1178a6909ba18e2127c27b0ab104fe47f813f0db9092e390817a848f3ca45d38a690f560d6c3d882268087010c5be423b83920d1211cc7a10bd62a9c44a422783e23f4c1a2861d0391089676787930cb107e67978f4483eb3cb43d3400b80161dca0f8d0070ea5078e803853c8393401c27341c1810212f2060c421018106ce3fa8b7c80db01b45c04035801a00d20d2c7891179060638a8b76829f0e3c4144107820e1a0a08cc49716fd044e0898118819716bc065402f865200ba0a5c2ef16fd00e63cc8038828f0c341c24139801a089a09ac3790479008601087430a9902860508b7a818f078c4c3404380861832050c3cd188e0f4203bc1250981011e75c80a0808701dc02380430b7a104a023c0430d02010c09a8147008e120c03b848516f60e540638138828f233c5c041398c6a010c4268135808e010c5bf84730825012e3db825a808f09640218413008e1a2c5bf86350a2a101c17a804315d227e4226404780ee010c02385bd0825011e5bb8047008618d40254047826a01dc023804316ee053c0a38135008e06940218b77029e07242398077064a25fc4b7813910e222c40a5414796fe2d4c382814713a622c42404147864e1124242830e808f010c5bb8135029e051c4fc8635008d053e5c08b4b08a5051e02181470c6a22444588ae113d623fa0a3c077026a2dfc0a38871099e22c4561814b96662ddc3c18043125e274c33e853f0eee24943c080830d5224442fe83010de201720a3c8af026a2dfc021807716ee21c42678ac3086e2ccc3c1892f13a61e0442e8cd318da0f4a09cc325141a2eba09ac1350d46010c5bb86351a4504d609a8b7700862ebc03b8b7b072a10dc40d413596ee010c5d780770656304a03bc07715861ccc1164077808604d45ae8077170104d60218b77105627bc351867f04ee1eec63b8943128e2dec03386351a7a1d14220803f13c1025e8038b8116f63ecc5bf87a90d5e243c53b40778b7e234a02ecb6110fe0942025c9ef008f1a8c31f40438ff6011c04b8473170220d43fd8047012e11cc5c0879108f22f0c23f840516f62df45928c3716e209dc1c986a30a2a010c02387fb012e2df429f847317021e4423c894d129e11fc59283d70d4604d431a805d16e21fec023809708e62e043c8847f080a2dec1c9847508ee105409c81bb16fa2c9461b8479178634b4416863505e601dc351813507ae051c3ff82f3167a2d144a6894f178609dc138804b13e60fac22f8ad50d6e1f343a08575159e302c0ff41478ff6011c04b847317021e4423c894d129e1a8c256879c80bb27cc45789850d22203440f848915ba240a021cb77051a060403c8bad04f600c4219874513e6131431a86e300ba289404082e30e0e1ff441283ef14ea326c021823880ef01f413b83930d4614540dd824f052e0a1438c8caf0886277c4d1814f07fa1f241f185cd00ed04e63fd84e1008d04d6023847f0ff6025c2398b8116fa1e4423c894d129e10145bd8b7104ee11d423b89bb086e1b040fc8433007e09ec1b8409796fe09645be4047812e2df40238a13158a230c5e34097812e1fec5c081350b2a04e40a38b77051a0e240c08a0f042e0f9c1124147808e1ca209cc0470faa2df209ac04716fe1f545be40c1870a1ed202ac003148225cc4fe809b131d011e0238c9316f9011e3fd80c116fe145404b81bb1702165402384f509d60c5c18f855912f5011e5c080c116fe025c5b88047042e1efa023cb810366367c16c86e51c022ddc33487731d722df404b80c116fe2e043fd8ac311860cec06180f50ef61964023809701822dfc5c087fb16ee18d44168b7107261454351801300aa30545bc897b01360bcc5c0859509e227a41f5822108aa117432484bf09e613bc0a38b7a808f3b3c3c9863513e620b43c18b71072609dc7d986a31f3621f4278824f002a091c76180eb0f9e29dc3b0863b06a6011c5c08b7f09e208842ca806d10fa230c561804f0a2a2f3c2dc813509e613bc09c8b7704ee230c5bf8ac30b2a145422c86db065a2dec28b8a970f0223f404d85fd181104e60c7813904ee2e04414843718be03e44cb8031194104e65bd853913a621c442985ff04f621040e040479e962e9c0f88f4b11862b0c8038fb3008e401c62e8f4b1e4212fc41789530cea142c0a5404796f604e4023878083e31aec0f890071e4205644a9850b105e2efc419874319c507c625f8b7a83670a7c2c24159878e0f044e9887110c5052e6718bbe82732dec3cd8f211e163c547948b7b1f6632dc1a3898a81832df412c40ad9586087c1108415085a282424f85270fb20d8a04bc7fb0b7e2e042e18b7d0fa602b450782f516261a2c4578b7f04ba095c351863508d20bdc34288dd012e1cc40fc8c390c9502b63fd8b7d0b7e2ddc056880f17021e440d982ac815b1fec2df8b7d16ee02b42d08a60815b1fec2e185bf170222bc1ac894d0f222df435182fb13e62e7417b8b71098a11a45bb882d01821f4c5bf851504c6092c09c80ad054e305c31a82f519aa0fe2056c7fb16fa092c13185bf17021f4c5bf851516ee170c3c886a305f622bc4f9846916e2131417b8b9d06b2) (ReplayFast.packedGroup 6 0x2dfc5eb8b7d142a285c4cf804f0dd60e3c10b8b77043216542eb82710c620354199812d0fca00fc38381bd032a271a0e0c3c50602175c0e085250e362a44501834b1269070610b8b7716fa230c18085d70cf21a5c5188ac5078a27cc50a8a17133e2dfc02786eb04321654163865f02f2280c45283250c8101a60ff854c8067085c5bb8679020627cc5bf804f0dd62dec10f82190b2a07045b0817906fa1c1c40b87e70fca322c3158033017e174c0cf8ad5114a20f454582f8806711145bf804f0dd60e3c2ca803305e201a445241c1842e2ddc33c8b7b088a087c10c8b7f0b2a070433881d90ba622943ef8d3883b3085c5bb867916fe013c3758b7b071e08642ca803305e222941668a4703b10b1e3838b630fca17f42fd898518610abe4f988c316f62dfc5be81c7142a285c4cf838f0b2a013c0108ac50dd6085c5bb821f04321a3c24f8277058e2dfc5be804f038e1bac562868f00420aba163c30110da175c187852505e61c6c60a82c716c205e4361800314820d9465f85d3059d0c3e34b89f311862b14375821716ee086418781790e0e1b0c2fe861911ea0edc476430f9186285450b899f10de235430d42c78086085c5bb8b7b071e086402f830e855f27cc4618a15142e267c47289c483b30c3c33889fd13de01844ab41c796fe2dec5eb814f071e1654387872116fa1bac46b869713e6230c5bf804f16d6127c56286ad0462085c5bb821f0432165413b830103b21a9405f85d3114a2a2c5478cb3038e1bac10b8b7704321bec15a41c784a219e40bc870719162e4c31581c683b3230c180869713e62dec2be8b7f009e2b141c7821716ee08640ec818302ee2e5c4cf8251061e27fc16341d996fe010c02786eb16f60e3c10b8b770432165415781bb167609d41f284bb052e21e450082b9024a0f3c4ab80811139067e5bb80d703b2067a187c67916f626440e08d29079d0abe4618b7f0086013c562821716ee08845eb82190b2a2acc57a8ae511fa058c18781b51a0612ec1578878861f2b143758ab30bf22bd461881630bea2a3c1ef41c795aa20f417c406980d2255a019c043042e2ddc1108bd7043219040da80330ff22eec4c781bd86960db438340d584f6184c2ac8a03114900865bf8b7d158a008423f8473072100865eb821f04422dec10a89f3019a035445c8b7f16fa2b14375838f0b2a1c3c0278021137a26b44d881c7142a0c3c34b8ac50dd6085c5bb8219037606f41898ab102f22b941be8707102a1f9c1a48c8a861f0b1c18741c796f62dfc5eb8b7d0dd62b1402780d5019a22e410f8221042a00844d689b1137a0e3c2ca870f13e60b7446b89ff093e0b1c3238775038e2f3c5ab43498c321502167c2210c8206d413d85d7058f1bac021821716ee2f5c10c867902f209dc3838bbb0ff2263c6454215842a2bc2010cb7f16f62f5c5be804f019a035445c8437158a1bac1c7821716ee08642ca89f3034200841638a15142e267c1678b7b16fa085c5bb89f31172086413d85d70cf20c92167c55905e222941678aa10c8e23d433c81c10ce2280c5f5868f10da0984153827700810b3e5be8a15142e267c4f9804311722dec1c7821716ee08645bf85950602175c33c81c10ce22fac2d38277177624fc020898f054e105a163c021008603340d0827516f60e3c5eb8b7f0b2a1c3c2be8b7d009e053c56286eb05ba1ab424f82cf05e2229416384bb0846148c1de42cf83421c840e3c0430c822dec5bf8bd716fa1bac562804f0d5a03541c785950e1e033413a857d117210dc110821f04ee0f9414b85f7179e10bc4fd8981098216645b2897507b20bac0bb8b51038e095206bc7e5069100860d089f316fe010c5bd8bd716fa033406a88b9086e0e3c10b8b770432165433f887f0796156445280d7142e267c010872b1542191c47988f5038209dc4418beb17761fe449582a70d0e1532010c87f142e267c021821716ee19fc06688b916f610dc562838f04320c042eb81c117d621ac2d38277177624ac49f854d004233ac36440d796fe2dec1c7859517ae0f2c2ac82f116fa013c38786eb059e0b1c5e783970e56035a1e5c043019a068413a8b7b071e2f5c5bf85950e1e15f45be804f086e2b14375827b079609ec5be821716ee19fc4f988b904320c942eb43cb8d5a0e5c5e7842f13f6115c1f484c10b310ede4e88c30872f2df443f821716ee19fc5bf804f16f610dc56286eb071e08642ca82dd0d5a127c06b87250c8e267c47981c1079e0ffc1f089570b31035e5be88b91a1d03565bf8b7d158a035423f847307210356021821f17ae08840668b7b071e098c22b8437062a27ec5bf8b7d158a1bac2ca8abf0e1e053c2ac804f036a15f4019827516a22e2c1cb80d50982035c1ca868e872f25d43f44395893e0d321c9cfdb0c3909c628282708713068c282864704e10b165bb86f9058a086465143858906109a1bccfd30c150dc65bb86a5133e2eec37f8a4a86d717046784359837606f4494434796f60e5c1668bf3079501de03b89568177037c34e80ba865b209c41e8b8c86571a843a6432796fa28543ad423b8c1608ea192c69d0382264451243179f362482189c8b10eea0c3e32383010bad0c3670082931a3622c420885a512aa2114153863513690c063508a3a85f71e1c3c28c6b0c8e18c41db423b83c608ea177c8c31a89))) (q (ReplayFast.packedGroup 6 0x27bc5f7417996ee19fc5a982c482cb05945bb40bb9442267a057c043015e008410b88a105de2df2057c0af16ee02ec5be40f38a5606fa057c0f302f2010c01088c316fa062c0578483090a2b8423f81b119e505e601080af08fe2b845be88c3042503ce0108b7b02f2230c5be818b15c202bc23f81b1158a2ddc0d1838f0432087c110854f033e11cc27284830b9e174c3da827b037220dc33580f3111621941e28334833f00844618b7d015e2b8423f821281e719ac01f89f316ee010c4cf82510cf2129444d83d3131e165c07987f882f3010c0108b7d1186062c57080af08fe06c44f98b77158a1bac5bd838f033605e45bb802116fa230c56280af08fe02f44f9819b0696086446189f316ee20dc67c88d104b9062e2df8d4482f309941498179090612142e98267031633e417d418b96ee1e3c165879e82f32df45628434815f2df456280211412010c057821711423442057c02116ee068c0578a1f16921e245be86eb158a21a468f86a1119a1cac52e8ab9038e0d0a05dcac50042287c0d18ae11a3e230c3958ab8815f008405785bf16fa28245628d10815f2dec021838f00422df450480bb0ade15b417385a1015e2b8c01040af836209945be8a09158a1bac3568a7d04622ddc00481a30d2e235c4cf8179052a0a4c5bb86790f0e067c0578bc882f31c7c12840bb96fa2b14375802114122dec5bb80bb0012068c1c78219043e08840bc80bb16fa008450481d10b422ddc56280bd0432062c61f883709660f6c607418b8042062a0bcc0c1042a15c42ea88d705ba22e434b869b133e127c53e8a7f03fe06c40da80c9039a13b4323867904521f6430c81d903562524413832d02f2138c4f389c884531f9432f8948836b1a5c45c8ac516ee00240da87d90c320e240ec867902f9002641e89f5001105f65bb817d035507fe34b88b9158a2ddc56f8a4f14a2046c3ec8619071219e438581d98fc20b5c27188ec83a32b8c010418b917220dc28d871f0316159a0e3ca51023506ee7908f150c76091a0d8c1bb036102ee01080bb0b7e230c6a28b7c817700845708b7716f60e3c02189f311862df450486eb033602ec06481c716f62ddc5be8ac5141202f446189f303360d2c3758ae103460e3c10c86410002074410c88c313e6066c5708b770b4220dc3cf41d18ae2175442887070cbe191c2f841c78ade15b40e388d70b420a4c17d879e8177010c0e88b7700422df45628a09017a230c4f9819b06961bac5bd838f043202ec10c8021118627cc0cd8ae10b421e7c02182930b3902ee2b885d511ae214413b81b5037602ea0e8c2770aed071e17781bb04c906d65bb866b02fb09dc5dd40bb958a28245708b770d5606c43238bbb11a1008605d88c300422df205dcb7702fa2df2010c0430042228405d8a130e42343a0bec17d123a230c05d8b270dd62b1450981b50b7e0c9c3ba41b5808605f405d89391966284c4618ac513fe008432240bb808602ec146817d036a24f4659859c836b230c4f98043004202ec5bf828d02fa16540da847f0ada170406f86a50b3906d64618043004202ec4508ae917c102ee0e38b7d073a05f449e89f30656230c1d083a3036a1bac5998ac503a216fc19380ba83a3010c65980210c89071e0be8b77123a071c0108b7f0b2a11fc2b685c116fa285c50a899f1851071e5bb8b7d02fa24740108b7f0b2a1bac5998ac5038e16fc19386470bed071e021827f00da174c13b8576838311441fa41bf852e31e20dec1bd16f505f65bf817d16fa11cc562847f072101767a588c3067637d4606823d0f462a9c3d881f10566072430e8fd3103a2e9c2f58f21053e01720dec2b914020f3a0bec17d16f901de24f807682fb05f45628a1311862f1a0bec02116f60e3c5bf85950ada16fc125416396fe2294258817d0ba502565bb8b7f0b2a1a942e988a511fa2a2c54789570306025408d832d161610220afcb0f143a286c4cf89c0804300845be4111925e1bf206ac92f0dad01a618a89fa80431c8410b8b77043e2f5c10c8b7f0b2a01a4010891d1666256406a847f142a284c50b85d704e209ec50183810381035610b8b7700422ccc375891d158a08845bf80d50f8a0c9c13d831c81ab086410b8b7700422ccc4ac891d00d22b143758b7f01aa149438d8c0514060c9c13840d58432085c5bb80211666256448e8ac516fe1654461811100861bac0348021042e2ddc48e8b3304ee27cc461821912b22b145bf8595064e03545498a8b151e280c3158271056a060c0af82f5095220e40b140d58442087c5eb821916fe165445285d30c8206d4681827b12ea09440df82b5156a060c06a411183a221c418086e70222166415f81bc838322942ac41bd85ea1bca0b1caf51569057e56286eb0a8a241c572816d0be6057c1ef874881ab2bd40b1402181aa11fc5098020832b174c01740d5958a230c5e3406980d2085c5bb891d0dd603542eb88c30601035656285e880d32b140348a1310d101a6562802116fe11fc239839080670e342d38d2a80431c8446181c716fe2dec5be804f00422b14375821716ee08641578a3103820abc4618b7b16fe010c5eb8b7d038e285450b899f071e165438780210dd6085c5bb8221043e08644ae827701aa19e4019822915222a245468ae5114a2e3c64285d3036a05e43fc8bbb00d20df206ac9f31186) (q (ReplayFast.packedGroup 6 0x9dc1418b77003216545bd838f0ada086441b866a8033230c00c801d16fa16fc15e401d803216fc2ec8043003a00645eb8b7b00be2dfc2ca837f04ee06840f5826e803b006400e85bf1aa62df200ec04316f6017c0218b7f003a058457c829b1e1a3b3c32c80330042367c2d38d2b0582030c716801917ae2dec2ca8deb06a21e4c286865b19ce0e3c21285d51f36053c2e085bf1a363d2c7ed85b10b6e3ecc2008277034209d4137828d16ee38041458669026a1e8c55380371f362df44f9803d18fa1d140a4805d0206043c3508631159e132447487c115420cca01bc0471e2a2cac5d3881d0f6607c415981c90c3a3f4c7ea85ed1f7605347d282bb0806095a00ec04316f6017c7868ecf0cb2010c01980211b3e169c69582c1018638b400c8bd716f62dfc6f583510f26143432d8ce71f36053c2e085bf1a363d2c7ed85b10b6e3ecc2008277034209bc1468b771c020a2c33481350f462a9c01b8b7f0b2a2dec13b81a1007a028455f8c7d06ee1d145a8891703da07a4015801c806f011c78a8b2b174e20743d981f10566072430e8fd31faa17b47dd814d1f4a169412b401d80f6347200cc8c316fe165402181a10032025c01d803700260bcc1bf8d131832060c5be804303420bcc13b828316ee1e242ca8b7b071e169c5928ac300aa2c945bd8463071e008413b81a10442154c2138a13034a000400e842d093e1474683899f00fd0156132864505261a94207818100aa0fc40d94037808609dc14185a716f62dfc0d08019012e00ec28a80cb16ee1e242ca838f00ee010c5bd8b7f0042068400c80970076145413b828316ee1e242ca838f0b4e087c2a989f3014a033435285d30ae61314178801d1a7e305c12a87c316fa00dc592815f03aa2be404a869a814b010c0d08b7f0032025c01d859d13e614542ca896d03d622da03bc26506d61914551852905260a5c06480c50d4a058c5be85d513e62b0c0af807716fe16540f588fc80ef09240b08af917421a6c06b80768133174c32140978ad211f423d8cf280ff29043a5825480db0684060814702720314321403b80322df45098cc08033010c5bf859516f60e3c03680190196145423984f110fa053c110803b0c920bcc079842706fe0c8c21684ef077e0f0c02f8277034209d42ce8b8b03d203ec22880b706dd00ee01d8b7f00862dec5be8019071e165403684f1044225a4561821908e6145413b828316ee169c4f9807f071e010c5bf859500da09dc1418b770b4e04ac09686730302060c47e85590ba600c43a28759173d01fe04c8fc71f9224b45318a8715220f4c31583ff00fe1a1417a883913d2060c35b84e9113e1a942af80968133010c5bd805f1e1a010c71680330042367c2d38d2b0582030c13b828301ea339c3088b7b16fe16546f58df5181a014c2868401071e01b4278822112d23ae445a87a31f36011c78a8b2b06a63ecc3d8821908e6053c5bb86690342248c13a859d052e026428a8bcf086e30bc4fd85cc81333d2c5d3881d1fa608ec7e78fbb1f4a29a479486391e421374186822e812f1194476403b808609dc1418b77106d006600c82bd16f9009e5bd838f04ee0684068862d067e13e4174401980862dfc5bd859500320dfc02f81eb0b3900664f9801915d223d200ccf0d008638b401980211b3e169c69582c1018609dc14180f519ce18445bd8b7f0b2a37ac6fa8c0d00a61434200823d0f463e6c01d80471e2a2cac1a98eb91fb627cc357821901ce15f45be814f16ee0e3c0d0892300320a4c14b8285049a067c3398181024a010c5bf8b7b0d5e00847868e2d0066367c2d38d2b0582030c13b828301ea339c30885951bd637d460680530a1a08f401d8019049a0a1414b8293008e3c544f9821901ce15f40a78f9b16fa2ddc1c78401034219cc3f28181030602643d18b2b06a63ae410c8fdb1f662dfc5bd827704f6009c0b387b1012e07c47a58345039218747e9881d02e2037204cc64300020bc404c80a50a1e077c05d86e303a6267c27f86b70a0618c419888f3077a0cba092c183036204b40958031132618dc092818e8363190c65088fd077e143c43c89fb1e96059c04b419f858237ac6fa8c0d008e3c547ed8b770cd23ecc53187b103e20d140e4861d1fa6207406e8f290c723c8426e830d045d05c67948f2105b20b820b3c29d196e052461d40199d722dec5bf80e70afa3f6c7cd8b7d0b2a0e3c03682770342340c3f488a51e96025c7e485ed196e130c523801903ee00dc35381d509fe05c4037403b93e600ec57488f480772dfc5bd86af0432010c073857d16fa013c0a78595071e01b4010827705062ddc0d0819f16f6111401e8b7d16fe16541c788a5059a2afc03d83390076072c63a83e315f2059c1a383cf01021b0a0cfc64104d6174c14b82850142264c4c0891703ba31d46868b7302ce13e457c819e824b1ae45fb8a4481430a5c5bd844516fe16541c7827703420ce419b803b19b2075c0ef80a1024a258a0d1c371131d05960cd81650cc100e65bb8b490ce600e43f286d304a1067e24f886d069602ee17482e3037902be10c85a115c21e7a010c8c30086067c01080af042e22840d185c115c227cc5f080df144602ea0d1c043033e085c146802104ca0d645628b7c833f00845bb80af16fa28243758b33158a0c9c48e8647034614145708ab88317) (ReplayFast.packedGroup 6 0x9dc1418b770f121a940d0803904ca0a4c335801b0536347c39a837a8037010c13b828303422ddc00d8b7b003a03240628007007200dc1c7857901e615ec5518b7d034a174c1768d530c92007c0e64039808600745be827705062ddc0038b7b00362b0c00c8bdb019a1a943028009143e2c940948b49018a03242d3821f018230fc2aa8d53039a127c1b184d70282149c53f89d913520cb457940378032010c13b828316ee001c3c481a10ab60994149801d16fa2c9433586a5006e0a6c68f873506f500de0108b7b0086169c13b8283003a001c2c981a10ab62a8c2a4802700322ddc3c48265052619ac5be801b0d4a03240628a1f1aa6032c5928851158600242c5838f0ba60bb432481cd09de173424f82b908a20d8c0a085270b461b2c2714007808600740668b7b00361a9406280c91c5a00cc0108d9f0b4e34ac16080c304ee0a0c07a8ce70c22001c7d88019071e3c346f58df5181a014c28680370e1e15642b6814704323ae445a8b7d0b6a3e6c7a5840105da005c2ea8b77071e27cc41b866b10a2062c4c78f2113d208e41da8104806f0064021801d16fa282400d827705062ddc00485a10d4a033400381a10b4e27cc570803904320994149803718e618ac4c78ad50f8e1b2c4438542807300640218021003a2df45048ac3017a09dc1418b770b42001c570890517ba2dec00d89f300123c3471680331b3e169c69582c1018603d467386111bd637d460680530a1a16d47cd80cd1e961a9406280c90cd238047d884010342248c01c8043004209dc1418b770b42001c00c801d16fa2824570890516f6006c4f98ac31e1a38b40198d9f0b4e34ac16080c301ea339c3088deb1bea3034029850d0b6a3e6c0668f4b0d4a03140648fb10802087c0608eb9116a30fc63983d30c56242c56a889102b63c844778239093e041201cc26505ce0a4c2a8806b181e263c208862b0cfe08bc56a8f211d8a1b2c0ad87cb04723f6c22488ef11da127c2718c9d039900de57089f314120024339818f0d7a23ec36288870dbd00765bd80430036169c13b828316ee00641c781a104ea16742bb8bbb052e086410f82210cd6030400e855b143e2df45928bdb00e6214406584270c9202b417684ef135626a415c8932803b3c340218e2d006600846cf85a71a560b040618277050603d467386110aee0054029850d16f6088400d821f01823ae445a801904322ddc0d08bbb0cd6167414b8275000e3ec41c78b7d1f3616d45618a09006e00640218021003609dc2bb8b7d14122b0c05e828316ee06845dd82190b42303c41f85b516f6053c7868e2d0066367c2d38d2b0582030c07a8ce70c220054029850d0802088410f80c11d7222d43d18ec30eaa08547a58deb0b3a0a5c13a8007071e2b842a8801d0c563f6c48580cb084e1924216889109de173424f82b908a20d8c52d8bd8806f1c3c2ea885102460e3c387814f042a3d2c2008ae107a618ac48582f511223c8411c8fdb084e1924216801f8b9a0ed40e0401d941220fc75c866b16ee19a47008fb115c215444428c7317ba346c31582bb0806242c0d688910375006e02182770506001c00c801d019a27cc352819b003600644f9819b000e168400f401b80362df429a8a0b164a2ddc3c48b4913e6066c570848b10a20bdc0868039023604fc3188a5b11b60f7200dc04304ee0a0c5bb801916f60e3c2b6801f0432308400d88370301007e0218277050600645be8b7715c2282461f8c72803b010c13b828316ee00640d08577177627cc10c866b033600740218277050615dc00c8b7703422eec4f9819b015d007600d8ae11211006e5bd8019071e1c3c2ea8850800f00645be8a09000e16fc0394007808600642ca801d0a4a0bcc010803716fa013c0798ac3000e006c5be8a090b2a2dec1c78277034205dc25a8a8500f6310425c80e901ca0f241e7857d0aa62a8c15c401b808609dc1418b770f12006400f8b7b008609dc1418b770f1200641c783e313d20b0a003c0430b2a09dc1418b7d009e00645bd838f0ada086400f8b7b071e0074179802104ee16540d08525006e2df400c8a09009e03cc0a7856d049a039c2be80070d4a2dec1c782f3008609dc1418b770b2a0f8c4f485a70035007e5bb80031962214200dc83710c1001e00d801f03e605dc25a807b0d9e12e404380e501c2127c00381bc806f0074179852516f6010c2ca8019071e06842d382750b3a0a4c146829716ee00ec2df85b116fa2824027881914ca299c525867313d227cc428803706c100ee021859d051a2ddc5bd801d0b2a00641c78277034215dc10c821f044208542c0800916fa013c01d82b70afa032c3878b491a2a2f6c0538a5314ce253434d8afd0dc6228c4cf86048077010c00e82770aee00642ce828d04322dec149866b16fa013c4288003052e068413a82f30a4a16541c7803b13be0f8c15c8177097212d201dc043003a09dc2bb80190b3a0a3410c8b7b043e0a4c3358b7d009e214400181a115862ddc004838f0b2a1604036829704ea0bcc29285a7006e0f8c4f4817d02ae227c44682b1197623b201bc00316fa007c0bb84b5150a1b3c25c869b10ca0ae437189e9133e263a00ec019003a16fc570881916f9007600c804313e6066c13b828316ee2df4504804f15861fac00e8b490f1214d408d803914da299c083401d8086)))) (q (q (ReplayFast.packedGroup 6 0x4de50f8cc08267183c24a412d96ee1e1c600401996fa3e6c2da801882532ccc5be41258a420a4455b411b8db2017a070c40101c100663d8801881ff080407f410d86b61ecc07a82b303920c5c08641198eba0e343d741119faa078a086cfd50725041e7ea860a820b3f4c0f140ff9fa60e4a07acfdb03e103ce28681f481d323ac3d040e58ece1e82070c7670f45030609b8b7080d310c4034401f97fa007a04bc5bf018100d604b8b7e801f003c01a40dd829e2e0206dc4730b2a0e3c5b48558804716543c6802307c6117c59a88fe81af2dec59985ca818f3ecc7d38fbb1faa03fc11d40c38b7e13c2060c473016d02ee574830909b101460c0805104c102de1888cdc816b128c2508712815f110468f4071865201c419140ad9e4210042f540a785260a1c15c838280e301c424840a5942601ca050cf21083102663978486812f167c194832302fe124204acb810f122c942208cfe810f0d5c5bf407f8a4e031a03dc57b0b1214a203bcf21080214c2036c8b10ba101ae0d480da80bb2f8c39a8d1e80ab097c1398b8a80a715ec2c640518efe3322023c3091781010e3998abd15b6208a01dc8b1128100e6574872108b5009e5bf8b77091a00e4087802680732ddc0b9848d061100de5748a13118600ce562846e804f2dfc4458b7f07aa2dfc577811880431b841aa401d9702253438b40099416002200dcae317022df45098b2515862f8c13c8735086633fc3cc895b0fde21945c08b7d047e2c9452a866c800f001c5c0801b129a253c4618b7d14262b0c626401b800e2e045be8a1304ee06843eb8cb314b1004e18380f480132c9c3c48b490ee1001e4618009000e010c13b81a100360074146821711421f6c1f280c9018a274c38887c516fa2dfc5618871176a004c563401d800e010c010800900362df456189d310a611fc599887104ee06846838ccb18ea238c57c8cd303aa031c14e87c3003a2dfc23e847b05d6174c2ce81df03ae12ba00dc007008609dc0d0801b051a1f6c1f286a513e6037a00fc483090a026200ecb77000e24740fd8b7d0e4e2b8431a8309106e0fea00dc0430042001c00d81a113e6037c13b86a50b3a00240f08b7d16662ddc48e803d08fe073c33784fd10ce313200dc00716fa2ccc5bb80430042068401e800908fe09dc2e080cd073a1fa41b584391776086410f8221114e098c3f8801b03ba24645bf866b15c2230200dcb7d166619bc438400991860022009c133112d002600485c1000e27cc06f86a116fa21244388ac3112d00264618043004209dc1418b77000e06840048939164e30443f4836b043e08842ad86bf13a62dfc5be88711586284c66989bf0e7a341c00e8d0510aa075c48f4009800e0024009893d073a0e3c4e985390d421352009c007002603344e986a51909004e004804304ee0a0c5bb8007034219145dd821913a6004c02185a704ee0a0c5bb81a117762df40038b3313a60024454890d158621c44f98b7f0b2a1c3c0ac853904f61a84318864302d2210445240138cd61202004c009000e274c14480430272001c0108277034200f400f801316fa2ccc4388ac31412094c6848af903960cfc3468d030ba6190400d401380420c0c00386a50222031409c8b7f002616541798cdf0a4a174c60b833f05921a9c3b687d0803f010c09c8021007a001c13b81a10b3a190c3468b7d093e0cfc5998ac319b2072c0ef81d715f2094c2ae401b83ae1b32004c00713a627cc004893d073a272a004c009000e274c00d8b7d1586007c06686a51909007e5be827702b1002600389d30012007c06686a51909007e02181a113e609dc1418b77000e19145dd8219003e066c3358baa803f008402181a10c8a151c110821f04ee0a0c5bb8bbb0b3a17544f98007123a00f42d38b7f16fa007450a8a170bae267c13d8631055a190c56a8b79114a0bc403d89e9016a014406f8255087220ca00ecb7d1586001c4388021007a09dc0d08d09117e077c0ee81d715f223f40e5833916a1002602181a113e6001c4e9827705062ddc2d3856f0e1e08642d0859516fe2b84004819b02ca1e7c33986670fca0a4c4138bbb0da61fa44e586a5057e18c456a83dd033a1b1c46c891115521b5200dc9f3000e274c1c7804304ee0a0c5bb81a10ade1c3c07382190b422dfc570819b0f3e0a4c5dd87e90d4a3212003c8c3000d006640e8fdb044d001e02181a1000e00642b085690c8a03240628b7d0b9e354a00cc0190b7e001c23f807316f90066003847f0032006c06480c50b9e2df456184348037006c003847f00322df47cd8ac3017a010c010800704ee15dc00f8fdb003216d400a8e2d0066367c2d38d2b0582030c14180f519ce3c342ce8297034209d42a780271d7222d430880530a1a2dec10f8221042a3d2c5bb8bbb043219ac2ab840113e60074790803713e60064021827716ee06845dd800716f60e3c2d3849d0f8a00c45d1836507d6026c0d5855f0e8900de7d88238803f088410f8384803b2ddc0bc863d16a619fc0d182608037001c00c8ae1003a006c06480c50b9e20645be401d8b7e32f45be401b808600842ce828d00322ddc14981a113e6066c570800708fe09dc2bb82190a9e19ac5e682a716fa2b0c3ec86b506c6127c2b2820909a21d3c3554007800e16fc00c8b7d141201ca003c007008600745be8b250032) (q (ReplayFast.packedGroup 6 0x27cc67d812d0211010e5bb804302e627cc3c38cfa80872ba45bb88370cd618d408984fb130501065be8003000e2ddc0218ae90e66178c649804080872df402180bf16ee2dfc574809314261bdc39b873504ee02542df83e51096087c11081208127010c020cb8116fe1654239838f0ae215f406e8c51017e000c11182f5166a0ecc1dc8277008203ec6978c1680872ddc5bf808d16fa2b0c5bb8003000e22e430d85fd106e13ec4f98ae9013e18d4421804314262c9437b8c4d04ee1cd4000894d003a2f4c1cd871113ee00c44ec8a2501f2147c04086d112021eb2021c0031c5a001c6d88d2b02321d744108ce716ee2ba404f89f300e23c341d480ad08023c8432c8ecf1d7219a4700800b069e1e4c63380e91e962e9c30388b90c36244c31a8fb316fe2e0402f84730b7e057c7cd804f1bd6207402187b31b3e0282046c2190f122e041c780c280e322e44e984cb18d204c406f4043958620dc37587210ed206440b0400380061ccc0218be316f9010e001807116fa010c5bf82f30db22ddc3c1882b0e6622e4220853f18f6314c2d482bd1702039c57a8ae71672165460a855d054a060c140838f16ee261445184e9013627a44b983b3077224aa038cb7d00062ddc3c18733117214fc0388b77000e12cc001882b0e66269a038cb8114c200745098b551816152c244860480072df403888b916ee2b0c220808d014a1e245098b2500ba31642998b7f186e000c00e80f118990236038845f017e2ddc5c0838f01262e041c7807108be02fc45c82f30b2a1c4c1f6808d057a15c41d583b9021603f2049cb7f15c61c045f188190e6e16fc39180cb0856259410c821f0442007c321829906460bb45ea80a680072dfc289845f16ee344c2398c151482000c41b846d0fca06ca046cb810b2a0e3c1798713012616fc239870f0ada0ed410f842d192101c65bb8837024e2df4561844100e202943c48a13164a14cc61b805d01fe007467f80f1133e0c244f0827b0e3e189401f807d020d01c65bb80071c5a049c5be8ac31d7236c43348e0100160d3c69581190eba2084673835f11723d2c5c0838f0b2a3e6c0918fb3023603d400381271c5a2df45c0838f0246046c7d98f9b0b2a2ddc56182f31d7236c43348e0100160d3c69581190eba2084673835f106e22e42008f211e9616fc2538d1308e612cc43e84f11832057c06e8deb0432087c11080710e7606040c28187060a02345c0800716ee12cc41b8721134d02366cf827714562ef427784c712d61044117860f02b603940568aa7174e20743d980c7011903d615e85711bd621d462d80f71b3e09dc5de80c701e901f60d7827709a211d423b8bad08c2073c2e9807d038a276c4f9848a820f05c40a481b281ff2ddc41b84730966052407f405d8882017207fc47305e6001c6898c190366000c3148a4112e627f404d86b902aa2a943b540f588023c8465688b5154e02b45d3810d103a29a43d98f2901ea04cc159822f039203fc20840f791721c845748c52818f3c344e9887119a603da046cdb11a562ef4208822f1f663d2c0998f2914d2031c490835d0222188415981c9020e3f3c0468d1b0615048e5c08ac316ee001c41b88b915c61c045048be3197a02f467487350b7e13c40278123031618a40aa876313e205b40ae831d10ca23ba09fc71f11720bdc16941279d72001c6d88b770cd238040058e2d069e34ac08c875d1042339c1af88b908023c847a58b7f1f622b8c5be85b5088228245f189710e6a02bc6348f0d195a37ac43a8c5b116a02b45d386070f6238b43ae887518b63c346cf84011e42346c0938f9b045e207409981051e5204fc15941498302052442f41279b622ef417288450fd9040e08188e71989048613b8121024e23dc08a419b800e36c400941999702085c1d380c9146d064e5c08a2f13de064c5bf8199042e06bc03c859b071e0ec451b8483090a09ec1948cf3140a11ac31b88070cf617720c9cb81042e10fa0c7c2f31319059e5c08b7702ce14dc02f4179958622e45998178808f001c02340a19f663c347908eb91e9636c47678659126233347948a691242031c08880a1068a13740e4822f020e3f3c100811f0821062e5bb870104c20d2c0ac40f787820f1c07b415982b22dda0bfc8af16f621c44e98b3316ee020c29387810a5e25842fe81890cce07f40c985670e2614bc5bb84e903561bec5bf82bf08e60bc4127417d915e2dec43889d3106e27cc31a85e507a62b0c3c0417993a621c403f417796ee216441b415f8eba057a0b8cb7f0a26194a0b3c277035e1c8c13482fe82cb274c115416396f6200c34a89d310e208ca0b0c26110da086c3478a03046a344c24c415f86821c8a009ce2d19ce37ac009415b919619620acc8370e05055e5bb81af04ee1c8c13482190cd5053e3528d40829b2a6446f8acf129a1c420a4c5a10ddd05065be8b2511ca1f0432b8c60820734ac16082aa81df2e0459286eb0e3e2b4421980ef13490246541809081e32e04081879919fd03be3cc87d681db2e0429a8b81143e2c9404c8b8112b633fa02ac0ed01e203bc20e86d900a904fe0e48a690ede0de2023c91d008e289a09cc94f0b05046608c871c826b10047908931026a04e2035c06b0ac5011e5718046821b2e9c303810c827302b4666813880333ec400c4139974e3ca43038a690219) (ReplayFast.packedGroup 6 0xb42011c1af000a2dec5c085bf0046085c1d380c9003e0ec2011cb7d004a000c27a81af007a081c13b8075000a2dec2228b810b7e2ddc0118b3108e614dc574816700be14ec03180f906ee1c8c13486770fca012410c821f089e0e7c12a82d1075e0d3405980ab15a5008e0128003035e09dc03a84f5007a00145bd8445170216fc1c780230906121400f8cf30276153c0148d3f05a21592011c00516f62e0401281af071e000c27a803d040e118413b80750b7e001c011800516f62e0401281af071e001c2df800309ea00f4103846104ee01d40688043017e23e430f88990532087c110806f10ae05ac0698501057202d4296402396fe017c35780db16d2259410f8221063e04ec2e4808915d201bc31b80290a2205ac0118ce4804b00145bd8025170216fc2cd838f00f20662012cb81000600145bd85bf004a01845be8ad116ee2e040018091141202f40338483090a174c01c406796fa2b4450480bd16ee02443908147071e00fa030cb7f08e602da016c02d016100fe5bb85bf000e09dc0d7818b118e340a01ccb77000e1c042df8277035e055c571826904c218a42334025800e2ddc0028b7b004a017c5c08b7f08e62ba401c872116fa000c39685bf0d5e036c046804f16d208840e1831f027618dc5be8ad104ee172413485db0eca1cfc0d38197043627b2012c07316f900165c085bf13a6001410b83a7018a03242e783a5019d00165c0800516fa1bac599887115a217145bb891d0e3e175a002c00309ea00f42308af9035e081c13b807516ee2df459985bf000e238c23f8a09029e2dfc39189650432087c110808900de215c0b580250a22141c10782a3067a083415088a70e0e0d2c00288c8803b2be461540039172000c00e8b7b1a8500760018b7b003a2e0449c803e803b000c5be8061003a085c0018b7b0b7e01545bf8757007d018645c853915861cd4116401d80062dec00e8b81127200fa00ec01d16ee000c5bd8061126e24ec05d8b7c80c3000c01f401d80062dec00e8939007d0076001801d00ab22e45be85390e6a2f8a00ec05516fe16542398fb31d7238b40038db116ee19a4700800b069e16fc0cd835f1e42000c5bd8f0b003a367c033852f0eae2c0c10c8015116a03cc2978deb11722ddc3348e011e422dec4e98f0b1d723d2c5be8f9b0a7221c456184cb10aa2a9c13d81310ab2047c06f82f113fa0fd40308189150e126c3d88411045e04cc79481f9174e207408282b303920de47e7892114d23cdc2d689510835019e001803e803b000c00e4055800601545bd403f96fa2dec4e988b9138614e409884ca803b22e45bd89d316fa185c29c4003800600745ae803f003a02945be403f8006007401f8b5b0d4a0e9c00e80030b7e2d6c34e86a1128a2df462787b712b619444c48b10807f2ddc00e8003034a2df200ec01d007e023c5be403f807e2e042df800303262df200ec01d007e2dfc010860d16f900fe5bb8b7d088209dc00e80031056019c35189ef0cfe193401f83ba803b000c5be801d1702023c2df807b042e024e5f1872f0e6a212c5b086a516b1023e571881880f7000c00e853680e72824584401d96fa000c5bf88af003a0084039817b142a0c2414f401d800600745be8b77115e0a7c4f582230882186c4448acf11ba278202ac9eb115e274c49789ca803b2dfc5be8003003a00840398a15142e27bc4cf8689128e0c240bd401d80be2df40018b77003a01cc2208a1504ee19fc4f78837133e1a244a38b6113c200fe317803f1a7a1d1200ecb8116ee2df400184b3088205d44f7897d13121a244cf8865142a2bfa001cb7d003a2f8c39a80ed003a096445c8ae3197a000c03c859b071e16fc02a8198803b000c00e8277007602945be403b91722e0410b8b7d1a6a05ec01d8a15142e1cdc184805f04de0a4c147863513e601145f6401d80062dfc0108055035e09dc03c88b905ee27cc09f8ae916fa2b0c5098b2504f2323c6268735000200745e989a50432212c57c84e109a62a6c205824880e32ba45618a13164a324c13c8c8f06ea1cd410c8cfe80ab22e42df8b7d05ee2b0c5098c93189a0e9c4a68cb2806b2dfc03c803500aa00845be8b2514262b0c28982f30b3e1c8443480ef053610343ca81830a6612ac0a58491011e06546134055835e085c1c784730b7e049403d818f145613bc02a85cc808327cc57486a517a61cd46434021970211cc3cb40038082000c0368b7c8007000c32c8ecf1d72001c6d88b770cd23804005804100421c74410877b0f2609dc03887890f06017c0494071800619647678eb9000e36c45bb86691c02002c02080210e3a20843bd879304ee01c405f8093014a2df2038c0030cb23b3c75c80071b622ddc3348e0100162ba402084291b3e008438e88210ef61e4c45c84011e4234ac41b861b013e27cc5de84fb1a3617f408188430fba319c074807113e618d445d8cc1091e2c14388407180e22df462d803b1c59024e7d98b7f15d2196445c84011e423ae47a58b8119d22df4073803b1c5a37ac673887518ce316c07481351e1a274c26583c1078e0302038cfb31d723d2c09a8b7d00e23c32020c00311722ddc0038041008602fc04982190f122e042df884b03c9024e5bb8041012601745be409396fa2e042df8003000e2ddc45c8041008602fc5f1873704ee09a457488b90cd6))) (q (ReplayFast.packedGroup 6 0xda457488ab00d200f41f28721001a001c09586f50ec6079c3bc836312de3362006c169001a107c63e8bf70056022c0a8805700b2054a006c70d1366020406b4005805200041ce8b7d11862ba4629800715d2230c013802d16f600144e98871166600bc014801110aa00345618219000600dc0bf81b70c6614e2017c63513e61794409400d96f6274c17f800c805b2df401b8b770052004400080270442087c4618ae908822b0c01687b918a500b60008437019a230c0038ae904ee206c4d789fd06d2088c643802d1366267c1028cd2804f0a4c00080cd12ca230c5be8ae918a5004600080cd1186000c0148ae90e4616ac2ca8b7f187a2df2002c001019a230c001803716ee2ba400287230dda2ddc0038ae900021c245bf8bca800b000406688c30052001c5748277043e088418a8263195227f441b863506d2204c20f818d0021000e017872f0e6a2ba4219803900520004066802f1096087c13b80270442001422c82630e6e2a74358881b0716000a01ccd1516f900be574802f16f9001601b8b77000a00ec39a80388077001400380370c6a2ddc41b878900522ba4461891b10be310a01cc83709f6273a013c56b00d500160038037004e18d45bb88370f1200a457482770002033423981af118a156c46189f311fe240c17a821d000a1c845558a9d09f6010c0128309006208145d08b7d15f21ba423081d5099a21ec02840058c6a2ba447f8903043a2ddc41b8789190204744098241069606342f3800510be19cc34c8b21160e076c1218ab8806f00040668029042e230c42583a715d2314c5be403588720c6406c400396f600045be8447000500be5098c8e805300a45c08b7d142600bc39a80948067082c0228308805f2df45618b81142622c45748ab8805b18d441b8ae910260634008874480532ddc5c0800116fa033464980290e6e2d3a014ca1315d2324c1d385ee8047019457840218d3a07ba00ec219100a33c200dc63513e6223c5c1400996f62ccc461878102fa244c00f817e800b18d441b87890fca2c340c6867310be1a645a280048007112c5bd8871164e252c04186631166012c4564001801200045bd84be80030024000802104fa000c222800900361b6400e802100021e9200ec277007a13d40d780750045006e010800715c60004004873311862a7c313801d003600a45be401b96ee008400380090e66000454f8ae311860aa4517801a80532d240a288090271007601080090002000c26d801d07590086000800900060084014802d0c1a2df2016cb7f0f22025c3de8b7c80530024014860d16f900a60018b7b088a002401086d9007a09dc27a81af16fa00b45768022804300243998ae9118600a40008009004224e439c8b271186001c3998ae905521e445be8a130f7a20444cc84f7145e2aec5bb84890a961a8a014cc5316f90086461800700121ccc57482a9017e000c000869f04ee2dfc5bd8b7d0c1a00dc0d786a305fa00e46288d2680132df44618001004204dc01a80010042287c01480030b7e06bc04b8d310012000c01485bf00020e9c3528b950076000c01485bf006600d40d7841d042e13d418880011a6213ac28c803d08c22be40108a1f01a20e3c0298373005d00ee5bd8939182100265bb878917b600245a480af010e2f0c5bd81770e6a051c01f4033800200845718a1f118600ca01ac0070002008404c8a1f0052230c13b8cc10b7e06bc01a80010042287c6608029145e2ddc02e40358086085c1d3826d05260102010c00100422df4616402196fe00a40018097000600045be8a131186186c4f980208053006c0008b7d185a00040148939182100a60018b7b007a2dfc0008b7d164a284c014803b00922dfc0018311088a06bc27a803d04ee00045be8a130b3e22e40a080350e2230ac03a869315f20d9c017404996ee1e2404a8837186e09ec39a88cd0c5e1a84561871f0c2a01f4083403b800600045be8a1315d2230c4f98b85004100e60018277035e01d401e8445017e040427a8001164a284c0038ae900761e2404a8603186e14cc39a8633137200e4122403b817e00045bb828f00e100e61048254805f0e542e3402d806e0002014c00116fa180450987950f321414014800304ee00045be8a13128a06bc38881408053177c5614023839e0c4405c80f88043053447088d904b5001659e896680030014000860d16f90016011800700021ccc41886a3000600142228b8100422ddc04b863513e61b6457488c310260e643398d3c80472dfc0008b7d04b100160008b7b097d00060118029000a00045bb8277007500a60028ae316fa2062000c00700062e04002802316fa11040008837118613ec0bd873517222b0a00cc01916fd004631a8ae9106e0474409834b0ce62c344274001807a09dc05f811506ee1d1454a83e5027a042c08b80010022005c39b899f0099008e0028b7d118605ec39a8022804b1cdc67a830880472b0c4018b90803f05945bd400d81aa2dea002c8b9000600140128023001a2e0404b8b7f0b7e14dc10b809316f9003627a803d08c206bc13b807516f611145c085bf071e00a42418485003e01bc2e98cf3005a0034017816f074e153c2ab80a31a7e02744b94029862213d40d7803d040e2e040688277088a16fc2758509028e037428c8d0301120dcc15c8b8b069a114423881430092) (q (ReplayFast.packedGroup 5 0xc6c2ac883b002e0c84478843b0011001e006800b16ee1e0c5bf801116f6003c3998005000600045be8b330882001c4238ac306061154179859502c60fac3f186f51a01002e006801116f61ccc0028001042e002c4dd83a506362df4561400b96fe00445bd8005042e04a4001800116fa0c0c005884702f10046006873300222f8c5be40118002000c00288b9001a1ccc5be8ac306362dfc008887710021c22008c00115e2000a007c831001b0004002839d00060c0c45c8455019a2df40068219042e087c110887716ee2bc4478853916f610ec21e810f04f62ccc43888550c820bb40078b77003e08dc3f1897712f21642007c00916fe011a006c00116fa22e4066884b0e4630f45bf800b1a6900265be8b7b1666165444083f50152002416a8a1305b6249c2c380e307ed002e23f8a130e11001e5be8ac310e22ccc13b8001019a001c49789d311721d1c6698081114e12dc3fb8b2d0a721ba437a812f12be1a3a002c005117100265bd8b7d158621c40c4807e800b00145bb800916f61fcc5be40099702000400184631aa62df2002cb81000a2dec49c80090caa2df2004c001019a0e9c5c080a516f9001600180230001000e0008029073a001c001873315d2309400180050c1a2df2002c003000e1ccc00088c315d20aa413b8029000a178422c800b001a00d45bb882b0f062df45bb8ac300110036066838b179e2dfc12c8b7c8017000c6498b7c800b000c0d7860d16f9000e0148001073a2df4001800d1186001439a853880072b0c01b8b7704ee001c00080cd000a1cdc134802907ca0074001805b10b21ba42d0801b0dea1cd457484fb0c6a088c18485d70ec6081461140038052000406680051096088410f8437002203643dc88c3057a00a400080cd000a212c110821f086e004406c87b904ee230c0068ac30006002c7868b2d00da03045bf83c701cd002e767802900020334003800510961c8400a800d1d7224c46d880370e6e004c0758659119638b45bb86691c02002c16f822501c22ba400e827704d2230c21b800f015a3e6c1a98221043e004406c87b907ca000c66680770032165400dc22305ea0212008c001086e2b0c06688c30052001c002884b0442087c01b8b7704ee1cdc134801d0e6a1c840018ae9008613ec00d89f306d2186c111855111ea00840848b7f004a0c242eb834b05ea16843dc847301960a740ac8031040a26bc4fd80dd009e2b4c682845704061b3a007cb770a7627ac3f2885b089e26243a888fe801b2df400080cd000e001442580290442087c18a8ca9044600dc5bb82770e6e09a427d830904220814012800f0c6a098c4fe80331186) (ReplayFast.packedGroup 2 0xb7516e2000400185c30b822e04574838716f9000e0008005073a001c0088005000600041818054800f2dfc002801116f6001c49785950002000c22a82f307d60c0c49c89bd135a26dc4dd800d001e1ccc0668b7d0a722b0c26f827b025e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800a000000080009000000000000010008000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800a000000080009000000000000010008000000810200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800a000000080009000000000000010008000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 100, 156, 159, 175, 205, 207, 219, 235, 250] 0x40008000800a000000080009000000000000010008000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
