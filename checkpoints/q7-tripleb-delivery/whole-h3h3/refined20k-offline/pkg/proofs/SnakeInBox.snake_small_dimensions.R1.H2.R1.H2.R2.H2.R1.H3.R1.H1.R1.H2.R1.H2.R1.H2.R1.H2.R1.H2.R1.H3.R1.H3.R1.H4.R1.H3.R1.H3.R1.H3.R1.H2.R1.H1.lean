import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1b62744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x13683c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe3dc037e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x149e8c288)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xc9d8c240)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13466127c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xff5f725e)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1646c1580)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb9d6c236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x125643274)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf0dda256)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1576a7290)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13ee76282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e264)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1736df2a0)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 4 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1388c0)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x14f69752c)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd1d9c244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1408d0)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x131832)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14e86c)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc2d7e23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12ce52278)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf95eb25a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15e6b5294)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144e82502)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x110619430)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x117197) (leaf 0x17d6f32a6)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(bitC h 10 1 5 (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c678cb)) (.fork (leaf 0x1422744d895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13783e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe6dc6250)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14ce9228a)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcdd94242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd619431823) (leaf 0x136e664ca)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1025fd260)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d8ea)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11d88a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x15aeae292)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdc5b124a)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)) (leaf 0xd219c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb5d64234)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12163b272)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xed5d3254)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x15369f28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd55a3246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13be70280)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1328b4)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x16eed629e)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc658523e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x130e5a27a)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xfc5f13e0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb296)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12781e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1448d8)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x15587a)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 54 4 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1288a0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14be9028a)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcbd9031e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13f84e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f93f0)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x1656c3584)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x126e46274)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x12c828)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x1596ab292)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12589a)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10ce12266)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x1766e55c8)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 5 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f637270)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14785e)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x123816)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13ae6e280)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x105e04406)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x16c6d129c)) (leaf 0x7e0ec1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc4581300)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d8ca)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14b866)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe05b924c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x145e84506)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11161b434)) (leaf 0x1de37c6784f)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x1548f8)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11b62f26e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe7dc8250)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14685c)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x122814)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x137e684ce)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1035ff260)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x168eca29a)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13c848)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf75e725a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15d6b3294)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdd5b324a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x142e7e4fa)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x134838)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x17a6ed2a4)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xb7d68236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12363f272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeedd63aa)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1488e0)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x124818)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x109e0c264)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x150870)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13365f27c)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12f8ae)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd296)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe2dbe37a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x148e8a288)) (leaf 0x1ea3cc71873))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1857032aa)) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba354668c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x116e2626c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe45c1380)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14585a)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xcad8e240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x134e6227c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xffdf825e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x164ec2582)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125e44274)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf1ddc256)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x149862)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xd9dac248)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x142854)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x133836)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x151872)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11e635270)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x15069928c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd259d338)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13a66d280)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x105603262)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x16b6cf29c)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc357f2fc)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12de54278)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12e8ac)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15eeb6294)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdfdb824c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x145683504)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110e1a432)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x17e6f52a6)) (leaf 0x1de33c5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 53 4 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe75c7250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xced96242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1376674cc)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x102dfe260)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1686c929a)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbfd782ee)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf5de4258)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14a8e4)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdcdb224a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x14267d4f8)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10e615266)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xb6d66234)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12263d272)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee5d5254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1546a128e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd5da4346)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x141852)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x10960b264)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16fed829e)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc758723e)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13e84c)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfcdf23e2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe25bd24e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148689288)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2043e)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x184f022aa)) (leaf 0x1be36c4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 21 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c668cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11862926c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe65c5250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14c69128a)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x121892)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13666527e)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1308b0)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x165ec4586)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xbdd742e6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf3de0258)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x159eac556)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdbdb024a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14167b4f4)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x176ee65ca)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb4d62234)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x139842)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x15269d28e)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd45a1246)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b66f280)) (leaf 0x1181df))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x106e06262)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14f86e)) (leaf 0xf61ac1d82b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x11f80e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12fe5827a)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x160eba296)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe0dba24c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x146685508)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1816fb2a8)) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11c63126e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x129822)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14ee9628c)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd0d9a244)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1386694d0)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x103e00260)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1696cb29a)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11e80c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12be50278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf85e925a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x15deb4294)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12681c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x144681286)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x10fe18268)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x153876)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb8d6a236)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12b8a6)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1566a5290)) (leaf 0x2023e47a8b9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13de744e6)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1726dd2a0)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfedf625e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14c868)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe35bf37c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x14968b288)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x11562326a)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x15687c)) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 4 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1368bc)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe45c124e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x149e8c516)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xca58d240)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1346614c0)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xff5f73ec)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x164ec2298)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x125643484)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf15db256)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x157ea8290)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd95ab248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13f677282)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ae0e41a)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x173ee02a0)) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11de34270)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14fe9828c)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd1d9c336)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x139e6c280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1318b2)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14e8ec)) (leaf 0xea1941a825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xc357f23c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12d653278)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x12e82c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15e6b5568)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdf5b736c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x145683286)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110e1a268)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x17def42a6)) (leaf 0x17e2bc4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1422744d81d) (leaf 0x2b7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe6dc638a)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14ce92522)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xce595242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13766727e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1025fd3f8)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x167ec829a)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xbf57723a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12964b276)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15b6af292)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdc5b1360)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14267d284)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10de14426)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 4 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb6565234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x121e3c272)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeddd4254)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x153ea028e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd5da4246)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13be704de)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x108e0a264)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x16f6d729e)) (leaf 0x720dc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc6d8623e)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13165b27a)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1616bb574)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12789e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x147e88288)) (leaf 0x1f63d4798b3))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x113e2026a)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x1558fa)) (leaf 0x1ba36c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae15429843) (leaf 0x117e2826c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe5dc4250)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14be9051e)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x121812)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13f8ce)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x130830)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x165ec4298)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12c8a8)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xdb5af24a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ce12422)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x176ee62a2)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb4561234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11fe38270)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1478de)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x123896)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13ae6e4da)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x106605262)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x16ced229c)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc4d82302)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12f65727a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1606b9296)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe05b9370)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x146685286)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x111e1c268)) (leaf 0x1be33c4784f)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x180efa2a8)) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 3 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 5 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2844e895) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11be3026e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xe7dc838e)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1468dc)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x122894)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13866927e)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x1035ff3fc)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x14224447889) (leaf 0x168eca592)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc157b2f4)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13c8c8)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf7de825a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15d6b3564)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1438d6)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x1348b8)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x17aeee2a4)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 4 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb8569236)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13a844)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12b826)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x155ea4290)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x124898)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c416)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1508f0)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfe5f525e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe35bf24e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148e8a512)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x114e22442)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x185703604)) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 47 3 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c678c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11762726c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x128820)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14b68f28a)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcb58f240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134e624c2)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xffdf83ee)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1656c3298)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x126645274)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf25dd256)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1498e2)) (leaf 0x1f63cc6d87b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12581a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1428d4)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10c611266)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1518f2)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11ee36270)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x150e9a28c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13a66d4d8)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x105e04262)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x16bed029c)) (leaf 0xda1ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc3d802fe)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13d84a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfadee25c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15eeb656a)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdfdb836e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x145e84286)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11161b268)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x154878)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11ae2e26e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe75c738c)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xcf597242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x137e6827e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x102dfe3fa)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1686c9590)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc05792f0)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a64d276)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x12d8aa)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15ceb2294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xdcdb2362)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x142e7e284)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x179eec2a4)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11b806)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xee5d53a8)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x148860)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd65a5348)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1418d2)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10960b414)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1706d929e)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc758730c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x132e5e27c)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12f82e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x161ebc576)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe2dbe24e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x148689510)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x184f02602)) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(prev h 60 6 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0xae15429813) (leaf 0x118e2a26c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe65c5388)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14c691520)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xcd593242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x136e6627e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x101dfc260)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14d86a)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf45e1258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdbdb035e)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x141e7c284)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10d613424)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb5563234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1398c2)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xecdd2254)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xd4da2246)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b66f4dc)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x107607262)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14f8ee)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11f88e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13065927a)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xfbdf03de)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x160eba572)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe0dba372)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x144858)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x181efc2a8)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(prev h 50 4 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x138840)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1298a2)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14f69728c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd159b244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x140850)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x103e003fe)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1696cb594)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x11e88c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12c651278)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf8dea25a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15deb4566)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdedb624c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x144e82286)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110619268)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1538f6)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb956b236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x124e42274)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf05d9256)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x156ea6290)) (leaf 0x2023e4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xd85a9248)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13e675282)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x172ede2a0)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x120890)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x133e604be)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfedf63ea)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14c8e8)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe3dc024e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14968b514)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x115623444)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x1568fc)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 22 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6fe0df81bb0729070e0e185948b6b1d741bf84e9098516ce39a85228b630e84282847d08f116be39287108b5b05b408481668b57095412883988b2712a42c945a98e821c8c370874a8b4f1d9c38f87290b4b1d9c38b88190e25168e35986b5072d168639887668b3f0a1c184459d8d2e1a7c3b945998c9e16622cdc2150c7a1666329839a8b2b07041ca4593891a1ad423c458f8ebe138c3fc84dc8b1b0294053839885ff0cb417f43698432085c1ca42158ec618e41b4863c8427085410983948afb07c40fb83988af7303460e43fb87f628e22bcc3fb146d15de1fd8a348ad30fec519454187f628c21d8c3b112a914f61d889528a770ec44a844f78762253a26bc3b112990ede1db894689ab0edc4a244d1876e250a267c3b7128113361db893e87c70f8c49444c987c6249a25bc3e3124912ce1f1892289630f8c49044af80162462252c3f51185128e1fa88c089430fd445f449f87ea22f224ec1a711410fbe1f7889089370fbc44743f187e2220a203c3f111010f96439840707ca219224cc40710c1125e39283c70a4112563ad806104ee025a249c1bd05b511de3af82f708eb121c27044738ec20bc40da81e488bf139423f84c0889f117c2308772815b02b41ca4433873e0efc30f83b48137026c3ad4417949629340dbc1b70ec10fee5168001145d0fce29885330a6a14dc1cd83ed8c16183c3b940338eb61d8401281ed0066026a1f5c17f03061d7c248852480571d6c04b802b01390f9e020803a8793226444d804f8792013c3b143e3923a0e8448f43b79276124c49e43b392561e8449640ed92ae039607280ed0eba12bc3af43b192920e944a540919212241c3ce88dc811723c404588f28017002c48188f111e606ac00583e907ea240c04888b31186235400583f5034e240c048890511d223ac46e88d11182105c45841ab918e1e6c464409191e623c445487931155002e219809107ea23141f488b707e6229c1f7889703560ecc1db83e307ce0ec40058c1b1832209a005c00b10690ec61d8884287cf0fac42643e387ce216a1dbc3e310d50ece1d9887a83570fb4444409187ea0fa40d383ef07e2236446d88c71192230c45988b5115222ac4518891110602441f283b710c6219442f885303562142048c87310da21bc04883fa88670fd41f481a711da23bc46e840d11aa230c45a8417914222643c6889a881b237446387971191101e203884f073a2142203c3b710a50fee219875a87eb22e41d188ba87d3069c1f988a4834f0fd41fd83e907ca0edc43a887710de218c432885f10a6069c42843fb87e222121fac3ef11250fce1f983f107da221a1f9c3ef11290fc643e800310fd0fbe445839f11190fb61d983e910f10ece1f183b310d10f8e1f383e310b10f9e1f583e710950fae1f583ed1832305c41243ed801620ca1f5c3b110810fa61d983e510cd0ece1f183b310ad0f8e1f383e310910f9e1f383e9182e305441143e9801620c21f3c3b1107d0f961d983b710a90ece1f183b3108d0f8e1f183e5182a304c41043e5801620ba1f1c3b110790ede1d98845076e0f8c6088c0f10390f8e005882a876f0ec441c43b387660edc6098c11103d0ede005882c876720ec1d8c757106d002e3a98828801300243ed800a875f00243ec800a875700243eb800a875300243ea800a874f00243e7800a800f00243dd800a800b00143c18006874b00143c08006874700143bf8006800700143be8006800300043bd8002874300043bc8002873f00043bb8002873b00043ba800287371d643aa876e87331d5c3a9876c872f1d543ac876a872b1d4c3ab876887231d34005438f8e7a002a1c5c6af00150e262d7800686df16b4003436d8b56001a1b5c5a9000d0da62d3800686cf169400343658b46001a1b1c5a1000d0d862cf800686bf1674003435d8afa000a1adc57b00050d662bb800a86af129400343558946001a1a9c4a1000d0d4624f8006869f1274003434d8936001a1a4c499000d0cee24b8006867311dc001432b88ea000a193c47300050c0e1fa800685f30fcc00342e987e2001a16cc3ef000d0aee1f6800685730fac00342b787d2001a145c3e7000d0a061f2800684fb0f8c003427b8766000a130c3ab000d09161d4800684830e9c003423d874a001a11dc3a3000d08be1d0800683c70e7c00341e1873a001a0efc39b000d07761cc800683a70dbc00141cb86da000a0dcc36b000506ce1b4800283570d9c00141a786ca000a0cac00706c600120c8c00706c200120c7c00706be00120c5c00706ba00120c3c00706b600120b4c00706b200120b2c00306ae00020b1c00306aa00020b0c00306a600020aec00306a200020abc003069e000209cc003069a0002092c3490011048619d8008821b0ce400440d985f2002206bc281001103560c3800881a7036400240d181ae0012067c0d50009030e06980048183034400240bf819e0012056c0c3000101be060800080db02fc000406b80de0012034c06d0009019e035800480cb01a4002404780ce001201cc065000900d601c8000806700d4002403180660012015c031000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d7a270c4e10ebd130e261875c843b08743b1457f800215fa1a3c3af068d18fe31f87628c7718ec3b1418d800206321efc0630eb20f7a31ec63d0ec50eb600183ac8d630e9c358421b84361d8a10fc21f0ec5088611087628447088c3b14283874e0a0a253c3a5094d0ea61cf803a85f70ea417d4037800600da23cc3a108f10626003818883cf079c3b0471985b61d92260c4c10eb912ee25d875c83df07bc3b0471783ca1d82389c7130ecd1c5638b87668e1f1c3c3b347118e321d9a25bc7150ecd12863888766813302643ad4097812e1d6a180c3010ecd1126224875a889b0e7c1da4445889a1d6a221c4430eb50d2e222875a801300241a543f1901e174a03cc4b700f2244404889071212244c22c875b11e623dc47083f1118e020c46441ab918e103c46440798eae128447988f103561284478875700f20fc447188cb093e1cbc1e4849b080e1d3c24c885d0f0a217a0d5c8dd11c206ac1f84079918e01e44644777838a071c1ca40e981d21d7a338c671101e19da3bac98b09da26323b7c29107291db6004833f0695027604e875a8ed71d7c27284748ccf1d7c2c7833b09d20e6a330c6610cce1dca3a7c74f10e1128625088fa86270c4c5ed476986262f623abc4a111f90f261e4889c8e5f1cbc45644db89b61d7a3aac1310f4604d23a9ca9f03f22a8229cc9d90a72276a32acaef0caa2bc23a8c9d90a7e276a328c68b0d1a19cc2dc83968c9b0724339461b9426060c508457193ce27643dc89da895f198c3b944a380c6017c291449d8002082c37542f785ee1d82215c7230e3e1dca208c1a1063a0ab2206c6510c9a1dca1fac1a1061e0ab21f4c3db0b650f8e1bc85ce8307060c2b8875a822f046408b8394876f0f6c22143b38ebe124426c43b1819617d20f5c1eb0ec10dc614682e10559094e1ce8370849f12242998526834f187c30d83968117094c127877081132a7c1048aa080170ecc3a883b1076e0fbc49c83e30946127400581a707d20fd448c89071236231c206808911922424208889a8113228445a808b1192231c4848907115222ac044842b0eb5022e46188b11182235c474808b11fd127624e88d1095e024447244a3895e024425188e91202002c48d475181da25821d9c97512e61d444b183b312c91d461f7893509aa14f4264c0ed12bd0fbe2648751094224041f784a311d51d4648b84a111f623c4479891512121e7c48344a187de239c472840d07e30f9446643ef87ca127446943e589421d443a983ef07e21d3c1f247538792227a3a8c72f115d1d3e3b087510e9e1d6c437839310d91d463af886f005e21b23a7c86d005a21ba3a6ca1f000e28823a5ca59000a296a3a4ca67039229a239fcb2904f22caa18fcba105ca2e8a189c31f17aa0c4c5e9431f863e1d9a39ecbfd075e2ffa252cc050012301a251c49d11ae129439783e911651276251873d0792127239ec72f11611cee4ec815313b51cbe454806311551cb648389090e5711b4233839a8e53010c01d472786ea107a37bc7670e1e19cc323c5b90bd1180e32386028ddb0e8c1cc46eb835a07140c646e786f6130a366c48709bd1b0e1e0852085932df41648b7e87f30fe41ba83708c6f18941de83b489bb1d8c26e88150c7d137631b876286771d7c26c833b09b919a65778af104ae19a43b146a58ece1c3c40a871689271d941788492897b12f43ae44478eb6111c35286bf88a60e6a357c2e3051e0ab2144c289055e0b0e16182c507311aa603d807d07290a7e14f829d07291a9e3b081ef04f1184e3048613073507263b281c90ec11a963ad84470502110a31cc6390ec51a8e187828d06111a7609f83988d331994335839a8beb04bc3c4813285cb0b943b244d989b21d7a016c02d0ec111c619685f488df11bc23887728b7b18cc2de46918b6e0e5a346c6310b6e19ca342c4010c6619ca18fcbd317aa0c7c39387628cff1b3c36a877283d307a43b0465d9322269a32dc9d90286276a32cc45508ae17fa320c5850c7d027e04f875a8b8b19043b14307851a1712143c287060d195e2b583d50a1a17aa25fc75d09ca12a423d84be8ca7122c29142cf859e1dc223bc2f508ed18be5dc83a91775095e577825715e118b65be8b7f0db61b741cd40a181421d6a2b7c39b0b0e19021eec56b0ade026a031c06307ba1d6a313cac315ad185e59b83a71671182e5f1860a8c1f0a3418043ab87562fba305c3ab17d9180e314867684f309e43b0460187fa1082246c4a9091a16c22ffc72d0e521dca183c30f060d112e225844889970dac1b785cc898f1d7426384cb0979112e3f1844a869f1d7425e834f097517f6361881b0d8d0fde1fb83b48bf71d74272847b098517e627384e08bef139c275877285d70ea417542c796fa0b1c5bf42eb85ba0afc17582fa863f2f4c18f8bd48beb040418443ab97ce0eac5f445f38b6e18c42c0857e8be3124436045ef8ad617aa2f6c5a30e1d17ae39984910a45179631785e48bd3143428583968bcf100420f45e58c5a0e5a2f1c52d100614922f0c4d90ffa136a2efc41f0fe2107217cc2f9073517763ae84b908fa11fc1cb839b0b6e16042e744b98eba12ec3fe84b88bb70ac43e082b28b8b1d9c08085c48b37166c3b145c586220c122dfc6330a1a10041da45bd8c620e5a2ddc76103da1f140f441ed83da1d822cac5850b9d)) (q (ReplayFast.packedGroup 6 0x156c24b40f3931603cc4c6485595de097c57843558ebe121c364835509c1214e5ae8b7090a31d6c0308096909f151c1cd484d899214f20f0c75f076612440f0484b936226e21a9c75f090a14ac1a984e090930324096484786220c22422c3df07c21ab2421c9d90a8e276a34ccaef0d322bc2420c2b704fa18f241fc303057618f241ec0c905650b662e282d90c7120ee088811307291b8e08281070729174e2e982e30eb9174e1bf86e30ba520e65638ace906f28ec0d18a3c858328ec2c48a3c857f0b0415f447b88f611e21a4c73507b60fa41a4852883c3078427048338a6220ca41ac7e10ba91fee29987fa906714dc3b9426195ce2bf20f1c26103c6138a418cafd162106c60d8818c81b303643b8482f81d61d7a15fc2bf0ee120b629a839a905712a42568396905326e44e647938f261d922e9c5d1100a174a3fec37d0ba21ff412287e70849209e1bf85d104c212f21b9c37304a50d5e24285330a550d361ab834d0a5520962e7823d0bad15be3b1859b0b320f142b7482386fa114c21248218b320e6c2c3863e903f038c3b2481d8eb611441e88448902b03ac3b243d787ae1132409c693070220461e3855b083d203e0758764901b0bb416e8718901312441ed87370a45201e2ab87f48ffb091411e84208ff7122429547f5895615423f9c37704a5037e06f83948fdf0de412947ab87861144211452d879e14d429687fb0a510f2e1e583b48f271eac38c476f851e1dba143c2870ecd1e260cc818c8d13012c10e435d861e0c221adc35b06ba1b022d4cafd15fe095c5718ac5159d066e0cc819b0abb1d8c341863889270b843b2828509250ebe34483af0aba16a23c2cb5916e51e0e5ac8b6c8a772d2c58f853a8f032bd4584477f95962b923becacb15bd1dee5528aba882f105c547474f94f22a3a3a4ca791529186e30d87488e9b277c4f944d789ae27223a5c9b513911d1e4da89ce899b13344d3473d92d2260a076c0ed12f91cbe4b4897c8d5715043c48af68a8312cc3c28ae0896712cc3c18acc8967126c3c08abc8937126c3a68aa68937105c3a58a90882f105c24d84b30a82290a20bc41714f5126e355849b0efe2822355c62f0efa27d2317c5750ef627822bac4d70e9e272a26bc4d70e8e26da26bc4cd0e7a26a2266c3e709ae264a1f3c0ed099a25fa008c39f0022084c1f340ed863e03b44b544b184f21aaa01dc39f00f60104089803a87c315d41f043e587ca1e4a203c3e511ee101c397890e863f0f94258862f11f10c4e18f83128f1f0c7c3c7473f8e7e1e3a3f2cb7917191f6e5bd8b8a8fb32de45c547d796a62d9a3eacb5316c91f4658a85768f9f2bb458147c995d62c0a3e2caed16011f065758b008f772b0c56c47b795362ac23d4ca9d15651e9627b8a8487f727f41fd47a193fe0fea3cfc9d713d51e764ea89ea8f37275c4f64799935e2702005c00b133d1e5e005899c8f2723dc25843e58f260f9446747939196238a252cbf3094914f65f884a489ab2fcc5fc44c997e22fe203cc079130d126603c8984801701e4005898887df12644b640798f26132429e84d500f20fbc49b4793893225c23c8c49912dd12965fa84a487572f941d5431397a20c4a3c7cbcf06251da65e687688f1b2f2c3b4431f973e0c7a39fcb9d063d1c9e5cc87268af32e542bc4577964e15da2b4cb250ad1185e59186170e7e2cc230bc617167d1e2656e878595921e0e55c878195461d36546874b882e29da27bca4909ed134652384d0899f29142674749948212ca20bc5410e921d2c51f8417149d1d2e3a58a5c8e931d2453543fb941e0fea257ca0d095d127e505849e8c37281c24d45418efe15043a68a050c3628523a6c74d14451dfe4f8877d93ba1dee4e3874f93661d1e4d2873d931e135e4bd84cd81da259a258c90d080d03b639780ed09ae1334497890b096103b607689588e5f23d4317c8cb11bd0f2642f83c88af721741e444a58af6129439e8c02894b1294605457b8af618bc39e8c008c5f1294604431f8c5e2edc18f8baa8c5f18bc5e147278e4e2ed418f8ba88e4f18bc5e045798af22ecc18f8ba68af318bc5df45778aee1cfc59a45778c2e2d0a2b4c5690e7e2cca2b4c617168114ee29d873f165d14ee30b8b3c89ef13dc29d841714ad14ee3a58a6489ef1d2453944d189a213dc20b8a5489ef1d2c53144d18e9229c2267c4cf09a2105c52944d18e962982267c74914dd12ce25984cf082e2942267c74b14bd12ce3a48a6c87f70fec259861b143912ce3a68a2a895f15e4257861b143512be3a68a28893f15dc24f861b1431127e3a68a26893715a424d861b142d126e3a68a248933126429d80791266134224cc0ed12b9101e20384f7099e12cc498440781da256a1e4c49f0e5e0f2424d840709321d3a16dcbad05ee2eba0b8c16d02d605c4393875c815b1d943a382db01e202b21dccaef15e219a425743b5873e0ee41da46cd8ebe13943664779873e00fc01d46eb80021baa373c75d09d21b9a31bc39f0c6d0fe61ce83f88be70e7c02f803a8b7f0e7c020820f0075164e00085f287ef0e7c1fb44cb873e16fa22fc45f0eb90fae0bd83ea87430e842c943f186d60dbc1f884ca8e5301fc1cf805d041e041c394475988421fa421347578ce61fd433d448d8d6a1232038c3a300e1138e271875e860b0c143b344df89be) (q (ReplayFast.packedGroup 6 0xb0427b8a868d8b1344541461789a22a022b4c617112913d6589856889e7095c3b1869909ea13cc1dc456185ee1d921ffc08307fe1d6a207c083081e1d6a0bbc1770ac21d721b6c7630d0616142db836d0c8116ee2dd88a083cb1d8436486c50dde06dc0f248cf82da1b8c0b347898eee0e543b78788919b09e413b86770eb50f5e30a83bf07ad1a263b1831d0d11224635985910b25102e256840a888f061c2234011801a0042122c1c504890fe61c683f88c5718ac1eb47f985a61fe2402c28f04160664375473d900a1d8a173c8910ec9099e13382e68927124c3b244cb8f221cf21ecc3bd07b2132a33bc68707fa19da465c4b7118b0d143b248c38eb6015404e48c18e621c42180c76706820c0245fc29f0319201e20285670a12201a122c29b048922f6588856891770c8c1cd4481890211ea45cc10902da04c22bcc295052e0e52266c07f01020e521f3c5790fa90e4e10182070ee103ce1f384cd0cba03cc4bb402f805e0e4c3af40a18d0e19da023c75b013a1e1c05040398072011c09848b795f2193644a8b0d0c2d08e6341864c815f02bc22c875a80d708e456d406780ce01ac098406980ca01a409848b588461f74212485f89d2217a459c909120e02bc442875a906320c42b44207953e081c550420395422a7c1018760840f081c3b047818f0214ea457c23515b51f36310820d0ec51a462dc8690860b1d9c18087cd06091fde075875e8a5314a43fb852681c31d6c0bd809c81bb10041dd8501115d02f606e80e1072902e615f80b9017a0b0a458c9c50a7227344f144bb8eba0e0425d486d8e4a21b234ec13d0d3916ce1ec850d0b6522be31583d9089922b64ec89db0ea215243b9457193d215c44e289cc8ba317441b381e3073522ae341861d10fe1a341cb47c3841a0cb435146718c521a8433841e98ec207ac3e181e88897112c3ad4789835a082c3c448a98ab6226243ec61d10f9229e25688a586ea094a451c85b10860e6a44cc68b070210821fcc4ad07f10b3e03f889885932df45bf82c9059d226602e83a880eb01cc03a83948ff30b441cc86db1131099613287708f7b16245b042218f7a08823cac3c30735067e3b1819f04451e2e04b8795013109260de8760848f09243e1824684471d8c111878b043d1b2e36587f90d8922860f481ed05ee06dc360489f8006096c1cc489d804a027a320c7630d06190244dc0c502592266001839a912f165c2bf488982ea04b2437c0c505592096031809e8fd30e5c2d185970b6e15fa0c4c0a903110db62eb882506da0e6a1ebc40907ad0bfe3ad80a500ae027207dc767022a0bfa07cc98b131a03e407d83988d7f114435f40c3825a030c098460f815202ac3b845ed80be16fa208c767061e183a017c02f0ec108761708410824f1d9c39985ec8247049c09182ac84371d8c10e821a8f971d8c0258889063a08763e5821c8fa30c5410e4695874a0e6a31dc7630e4a21ba2bdc7630fd218ea2bcc6950fa114ee2bd86950a750b6e16d85788c2f1a5430b479187921e4230dc2c10c35133e16084ce89a30b0426847a585821e9224cc3c909310fbe1e483ee80f30f2403c44b387060b041e484b315bd105e1c183c90582105a26bc3c90706135a2bac3c9070615d22a0c38305820f242a0449b87060f24160849b157503b61c183c901d918be1c183c90c5e27ca266c3c9070613321f3c3c907060f9a18fc3c907060c7a048c3c9070602423ccc00b0f311cfe16d873e86270b6c189478f85b61e3a393c2db0e4d1f5e2bd87d68fab15ec3ea45698d2a15a22bbc695162e15da44ac57b169d16262bd8b50834716240d187628c471d8c1cb86230b0a18e2449c0ef01e20e52448c7ad0e31111e3ad818b070e111a447c75b04ee027404d805d004e0e52446c0e30eb9201631d88050c79188e3118625072d21b6343886c911727640a889da91131d8c025831d0435221e39984910a5522164848459120d101e3b18ac704ae101a25dc55b0975220e0bd807702cd22061c183c907ce1974266877512f107d634384030ce507ce0f981f50ee10136025804d0c7121fe2dc887d8d0619ca424c31d109121ee3a98a9310f329d453e47ff95522aac3a98a750e9d1e5e29287ff0a45002e1e4879710f625dc41b8879001521ee24c800a906f03cc4b1457b8eca2d141498b46879324ac065892c85b70b6c3b2438387920e0c2bd42c1858220dc3b1469596361a5458c487987de01e2410c8210ec521de20483d50899102e205838d0fdd0a1e3b38329050d21d6205838d04a516062c0858b0afd0c8e19186c890e7102420583969047114c1be88230fcf1f9c210445588aa115c3b948718eb611441e7844490df1d8c2c4886d878e18e23f4c7e90b890fde1ea83f68b9f156c1c085de86cf17441b385ce90d70e04070875c848b06bc0c6423d848a08f420e45e18bc21d7a22ec75f09ca121c26d432386ca1b02185c32306160c2222dc45d08b61dca434c0e30ec9219e3af84e5090a138a432c7330ff520d641a85d690c707fc1cc48618eba139423f845f0fc2130a1a5c28b05d20d2a42fc4e5073521765c38b89058e2da45b845838b0615fa424c04b109103de4c580f71319216e4ec854313b50b9e1738319068d101e5678ae315f10f961ea852281230f94048840690b329f454944f9931613e44c6485788fe) (ReplayFast.packedGroup 6 0xde420b44d781060de426b457581060de42ba454184220de404186ef0a8103b604180ec8c5f020c1bc862e8123020c048465d86f219722ecc3790f31002e1bc800b135e270a1d5c5d90755182e2ec860a8dab084455f46cf86f226b2358c379135519fe1088ac0856314cc416409980aa0262090c0c906220ab206cc2b101b20ab409082b089370de410880831516126a323c65b138905260a487708c130314486400984ea00222f6c0c9121917665ee873917bd109e21187df084d172e0a8814d0731164e084879e8aff1d8c30a86870c790de64d0810b13450dc654f860915410c1e15a87a305610c1634e8754849700b40f44103808a1d52029c1030ece1d94029832d0495094e3de8b7484971d9c1a0830682071d941af836f02060de434585930b6e17a2081c36306be094c4958053020619fc0d0831d05c20dc4062824b0db60ad4146828f0e221d043a183050d5217b4449430586c615fc3ad87291125092e2ec85c30b961b2c3b0835f00a60d8c129892b0cfe16444028371037a06dc2c583050e22031c17084910a1a17a446b882b0496083c05645d98d960d7c1b7867f0b161a2c1c086470bb115fe36786d507fa15fc353c4550ab2226234ac17b099a059a182c10306090dc61b1835f04a624ac33f81a1063a0b843b081bd06e20aac15687110db60a3c365858b092217a446b8929124a02b2340c26f0f0d037e07380de8cff038c3ae45d78e9e17563a6861a8077017c107803a8b3b167426145ab872a1aa41b485f286d7100c34585b90ce9094e3b282530a161d942de87610c3a1d8c40288930e5224a43ad425381c61d72125c40310ea094c3ad802d00c209dc12581ed06d616aa2c9c5d70baa1f84071875c86df0d841b786ca8aff0dbc36a867f08aa1a0434d86b0871307243f9436b8c1207dc1bc436386c60e24365431f84d21a520d5c31f0107231c46481ab01061d6a1afc35f06d61b2a2b0c617152d110e171883c860b0d043e1405389220c8c2b083050d96014c3b381090eca1d9c14683410f3d102e146879e828f15f40a381f280a70d8c1b0835f0b1606dc28585030bd2042c205839d0eca1d8424880530ec21d94071875d100a03bc26689290eb5014e1bc81bd05c20c74173876f0e52010c10783a90eb6018c029856b10e60e342f184430d4e15f40a683f088171d8c30e892a87e3031c097431f863e024444288f286f30ddc2dc868b0ba90d963b782e6860b124419186db0ac20c143b287610a16140c1b2861d0b7a1d8c1ce8805124e1d741bc872912521d6a1bcc8930ec90d963b287610afe03c4071875d06f20b84173876f06ca0dac1c485930bd216e4205875b0d161ca42e243798eca038c3ae80f106de0d941b585930bd216e420583790eb60fc42ea82e50d060b9c3b187290edd0c163b28767051a0dac1c4810b06821f34495830f060924ae3b186830b891f363b3828d0f9a0c44180c10b060124a62dc840a924f0c7417180c9121e1dbc15949258e521d6a2bfc76506de0d941b581c9037a15fc2f4868b06ee1752405c76505c20a3417346c78d8e202c36448098ad620223e5c1a3034221b234ac76303421f2a332c25b0cca1a52491c4030fe5248624f89e313ed082e10583949237246c387491f880e1932436c86d0ec524763b183c71239127e377849e8c371bbc30d44af8dde12ba3d0c6ef0f410fee37783fa882f1bbc20b449b8dde126a48ec7630e4a18e248dc8010e2124661fe868b0cf91a5634a839881c31d6c03080e0866f0ca419b8714922f0b94171836707021d7248ac675103219e2489c6930702107a488c7670e4a186438945af8ece18742d7490f819205ac37180430259043e087821900ba1de2425c65515b515c64f385710a72212a486c31d02590a4e14987649217038c3b244fb931613ec4c6430d861a0d1a482c6a111f1240e2b584910a5d24065c28b550f0523fe5be8b7f0dba0caa47eca9f1542022443148fb89c6138401682f70e2d23e643983970b7219e2260c4c30fc2130247bc18b0322208247ac4031155238e47187628b3b139c275859c91df00141cd48ed85e20af2475c0770eb523a609e813291cf033c15a48e5916a1074207817702cd238e3ca859a91c3060c1d948df871a22523c3c14102761dc2219c507086507ae3b081ef0f0e07aa46dc5050a0e0e5a46cc18302cd1f7654f861315411ec623f853309ca129a3d5c1830ace16b2132c26d04c9123e24784788cbf0f0c3ee87aa88d3161c32f863e88c7118c234862c8ddf280c0bb8a0080f31bbc03c8621130101e603c89988c43262c4c689790f6225da108cab7156a0844310876286572df43fc8b7e84f709ec19583968f671ecc09548d785ee0bc4364444d8b720dca183c3070ecd01a61de844c80cf0e6434e8049007301a4033803900e123562c281a70afd234e39985030ff620b429548d18c9a00be57c8afb0caa2b6c3be402d805e00b43ad48a1842218743b148958ebe15ac1d943c387861144212480393b205344ed47b9864204b23cfc76706220c123cdc79f0f3627644ed89d10f7227123ebc6830c3a19f215cc4210572107a3eac115110518463b384a110061c422c4ca9f0c222a822bbc5770b11133e2bb87d4893f127c267449989322662377c079133516262c487d68ad316245b144f78ad22bd458744d189a2)))) (q (q (ReplayFast.packedGroup 6 0x3f444146079066181c1f949138d260e0420e48e7818e0b1415748b584ee11ca444c6911231120e1de89128073120c01c486381922222104c20910c51a0634186910ead123e031804680a31d6c2c6839900a2011a0f8c8e7055905362d1848e8257031c0a6812a835307c40d446478c4e1f022b7c3bd1169111634081ee84031a44339414783e207dc0a3414b8d3a08043c341478296051a0d4c1a903dd07fe30a86a112cd02261e6864703fe022441f85d486671c942b742e985d21112004c333001102c639284a080731a7401c839881331d6c04c80b085530aa415385f492e703d41cc49718c9a24f457c43e38b720f8a4b7c0cf025525b61638b82829f0b9438c414b829e052c1cc428381560a0a4b5cb910e4d192e1ed85990b221cdc32542298b9617d201cc0450071089e11382290e2d25a6063839892cf1a0c3488678912f168c44b4483827a259a23dc48308f502be0578b7c92cf031c2fa481b851a1c62250c4b710361282477c9e3095d1b1e2a188ef0b95122624486c692c30df42298420816302c41cc4959835625624afc84311161fe217bc2f70ec92576556867e925f23743ad88f1125e22144adc5d50a72186a26bc61b09ae14e42ea49598996252a46fc8df0ebd255e3af849103c2251e29189470a552556399875f092217ac44381e1128f0a2c4a348e391fa0e8c3ee457b8af6238a4a9c76115161d4c12e457b8b0e15ea4a3c6c906460d341cd491d81c61d72252c69312390eae1d584a48abb16142ae494580ae027a44ac32d06d20c22059c0b31211074e0dc81d311291fae0c387ea91632be427a485b90b61cb23d2c6c5152d1aae4a987dc853f0a7c355446f921211bc4834471862a0834238464795161d8453f8647152629d43a983cc80e71d6c03987a48a7b124419144c9899214f231cc3bd0c7113c6458849e89df13bc2788772924702443974917955a1b3a487c315009604c246aca750c8d23463bf88d08f4b017404f4037804a00da39dcae915f9191e3a4860b15161d3a26dcb8309b5186e4d885750baa191c30d4147828e05140f9414993b2276c39d814887ef058c09c83f68f43004c006890e8d1f16dc0b288d488d31d8c347846889a31e8426843fb87f613423a6c7a10f4913561fd87a487570eac26a44c98756132233fc67f0e9923de33f8ad48d9f19fc569449989321b3a03cc0790d9d12be4fd84ae8d63265c35845ab907616aa418c8930ec91f7e40087de8713100c1c440b5816a1d8a3cfc2e1122d0efe30f83be8f1b0eec3cf44818b72248a087c073021d101e254848084f71e3420341cb839609ea166c2cb059a16321b9c38506e51cae20e88f70e551e8e3d18b7e834b06940c6462f80b6025a01ec0510079186e317861a80e3012403846d3928a2df2057c6d316fd02663ad80af01311fee2b384fd0aa11fb657488308fd71d6c0c587ec8f2f00b404b47478802100c1cb465d8cba1d1a377c72705b61bba3b4c72709b51b5639b83db0ad612443cb460b95561b52296c9090162241a26dc31305b60eac3b484d50c1612921e2c277128d02d61e2866b0e7902ce48380b30169093e29687fb073509063f5824e83bf09040ef84da92a70e9447e4185830a1d6a376cb7d16fe18b416982d10dd9111e3968416885f111c1cd439187160e4421784b092a315a45ba494f8da21152117c22f083d1fe636e87f884bb2a4c1e6425995de2bc412c825d0ee1164e2c98766817702ec05c466593f212ba12fc25f0cc9252e4ca86b0928f08644a343bf877e252a1e6caa90da906160c28494876b0f341da494d8d061d5a4a5c50110ed252633588fe928f0174121494592562dfa3a5c65d1375183632e874a8b132a7c55085890c1a1dca4a1caef15e2215433249418ed2182a2ebc5d70ef524fe53f8a928ccb19ac332493d95c624ee55486d5159d07fe54f81ff15411ffe3ff86d486ab07841aa49398ec206a40f881ec926f20fc00288a2926b0014396493395c622da24fc9f7093d24c632e89bb139900f601e83a8925f23743ad88f1110a135a05ac0b50ee124b618d8770917706b40c6435586aa22ea495c2d105a60e623c6cad115c600bc3c68af88d571aac1ca492786d2211a226c385089921be188886e924b018c04e43cb87960e5a20bc41709361dec480c75314e923263a7877a8f1705cc136834685b30b6442f44ff89fe14041cb47598f161d6a2a0c24108390fde2f483f6842308442a08adb0caa1e022c5c37b08a61d622c1c58b0b0511e624584788ccf1dac3af839b070e199a463c4870d8f1b7436344238eba13a41bd84bc845f08bc21146ef86261da4377489f90aa0e6412dcaef04b62bc23ffca8b0ec229fc54987fe91032bbc5788855113e1a62426c3bd07ed20fe4ec85cb13b51fb635f8447070e1fb4222483d87460e6a416c215107e0e6a3f9c6930c451f7e28285070c451f36577825915e11eee0ef841c8f471b4c36c877286ef100c1bb841e8c8b19142bf479f8a020fda3c6c25715891bbe1d5860b10991aae1b486ea8a772da45b8890087931e3430543838d0e18541bcc3fd0d4219e2160c6150d4219da079c3210559020e1bc808301e50846108808306f21bbc29d82c107060f243558b088f330de404188808ef708443bd474d84221eea313c2110c4d12ce108808306f21bbc25944178106) (q (ReplayFast.packedGroup 6 0x1eec46449b3870224a42cac6910b2a0e5a15ec0cd057924561fe868b122926be3458378935b19942b04985822a1f0a344c28505e206f434441a983520e624a5c985030924b6075875e82031d9c080840a8d630c5c4964621850a0c1a0d5c1ab12961ac4310872e906f25cc1cd40f78baa03dc30647158cba248424f869d8cb6269a06dc3ef01b6258a076c75b11e2221407645ff929620dc048442b885617fc38a44d9805213621e2c02d0bc1081619481b50789052e0a582050d3907ee33287b6829707ec0a546618cc2217a4d5c72f0c1926a62a184a680d3100403449a7938a18323dfc2b30f7e0aba3f9c7f30ec50246048894b0d62188449149a590de2604358899312ca248a4acc75d12c61dd44ac49918bb22642367caaf0d9d23de55788f68cff2abc33f47a9955a23da362c6c50f51268e3628a988c2f185c3d448bb8c2e2a62257c9e5095d127e4f2849e893312644de400b8932002a03cc0791379200603c89be899701e40054083810626ea0d5c1ab09951e460d5879081230244265470f85ca0bdc38c45798e1e1d9a27fc8010ecd11e627f8478837f06fc2bc48078e8a201a2d8c4a90b61019e00e806684371c9410d41bb837622ea49ac20d1269102e205876692f3083c4bc414d8a1605320b1c15d02c5246e48d8766909b189442642fd85260bf22aec7631252069c2ae839693231e6c4c883fa90df02443c8477b938a14e44c6473787b61cdc48145538aa613f420287f4810f1634043474f8ef6135c3a747bb8aea256a260c4c10eb907760ee87ba852f0a5c43745f581a617d2302cb5516ba217439383130c0a0eaa0cfc19f0ec509462c082b0833f09440cf41858eb600a40c245e5803e005c0b6869d008a03f43aa416382ca17940b149a1897a032c17282ac890b1d7c2a18867090a00b4292806307b6027a15cc381057101c609f825500e11f0e1a087c288fb22843b34479872e11f423c499f91261d92305c60b15161d3a4cec843111623fa27dc97b09f624da05cc76304d202e24cdc0f10ec926662b5848b07d10d1e3ad86a1068d2136286884c8fcf168c3b3470f8e6a17a438744258fce1092331c4c9068a0eaa2d8c48b0b610cc6577866315e109fe0bd82f104fe0cc43b64997864a1dc2090c2e302411ede54587610f521edc480861683fb07f40fd49958b7a049a3bcc6e30ef11c5e3b081ad038a1c5a4c9c75f12ee1dd42fc49918ae21992090c28d02411a16345868480cf005c00f8066931f08341ca811712f11ea63d48a8b152d090e13b8061035a090a397c1ab0e5d17e64c0894a8adf1a1c200856e8acb1d7c2b285f88feb159c3fa46018d7e18022e2c7630c2a17124c6c9d113cd1ec62968936876f12143d842878ece083414343478eb615ac1db431589f60d1a110c763041a0c5411044298d0e0f1c214498b877621da4c4c2570ec5261e13a8770930b03a426648178a9a129a33ac675102e19ca474c0c711d11656349859493070c8418884a0926b0c3c2cf44f9916613e449a80f69003168c40041a583260692489c04b0c121e223d3c2f70f4d11e6415847884371d8c19081a104350c7e18f87628af315e41ca83691177065c45d459f8652167a145c52b0516148a064c0cb019212e23f8c8130ab60f1c3f8891290371d94170881a870b1d7c274838509bd20f63af838709d2163a1a3c4f9107a03da166c2cd0c1d05ce0b9834691831cdc4ab40999212026448342fd82160bf2400c73111822004387497f8c9a095c57c42fd85fa1c3a038c05900e125f63d68882849b06d413b824c8b271d9c14683410b25212623187a28243068c09047998b7a1d9a0bac1751091012618e804881071e64041875c92e70c0c15b852488971d6c1fe86a108951ebe1a086a2893312644c5807907de25944b187af1319225e34889728133116404c457b8ec61a4c2bd414d82ae0532413c8270eb90226044876082c7058c44b43018a060c020d4c1a90ec122d645a8760894b12943b148778c6621da14ec21705391b1e2a386c68d1f057434748c191821d9a4bdc01b002e03da018c1ef00621c5a3d9c5910d951e9e3b287a70e3113d627a87668d130b8417344f58bd2049a017c02f09e9128625087668c0f05dc2ab81668bdb0c740cc86068bb7010c07f812c8177032418e87b30bd902e63b181a10d1102de05c80bb016e0b0a0a8c1510ea912ee3ae847d09750afe14282bf0bb50126024812e8abf066415744218702157c210497980820b3a3c9c76505c20a343c948bf917e0e52121c015001e0da4196824292eb057409c81571209202e17b880a90b7135c42d85d490ef143443b496d925212341cb48238d16208a2d2c7670a061ccc2d242718eb602ac138809c928b09e42dd47858caa2b1a302c9410c0a1e144b682da90db2bec32642f98afa16ea117c22f05f119de30e867683f707ec3c347e98c521fa23b4c7630c3a21b2357c75b014a2512303c0c90d5d18165b48b5f16e214ec5c4876887e7181c30283f2853b0a7437542218ec6088410f45719372274c2b840f589da03d43af4973872e21cc3f74473805a11ca112c1a10449232e1a088ca923309f415b873c8f471e8c5be47c785260a3438943a9807e218a0f3c76103ce1f1c0f640f980860ea207bc98b131a03e43ae87750ebe03dc4b9452f8e660f3c297488382da) (ReplayFast.packedGroup 6 0x1ccc40580e5143f237c2d1835489ef2da4562876316aa26c446e86ed126e250c3ec88b104a62e1c3778b8316e22d7427b877d0936232420b83a5143b27e43964a1b851a03c407788949433201c3af44bd8bee12f43b94a138eca038c3ae497b92f614b420b4a0b825e1d540bb80c88247068c09149e9951615824d5c50b1331126e4d888c913fa27dc47e883f0935262648b887b13fa27dc41f89208e43133431c44638c3215ec3908a8b0c32195446e8ac50af606ac38e8a0508de118a43cc97713561d7a259c8dd0eb623c4259449b9166126a076c8dd01d921b61e68909120e22cc23386aa8177258c0b580ba88eb1d7c34c825508e9096e12b89e90ec503de4d8885504b627a407b47b192ba271c3a988788e4f2d545b488bd04a615dc3f2864d09920f24393885d16ba21b44c488b68c1b26c446e872f0c1a1ec24fac909120e22cc23386aa917f1b4c4a188be93d327fc401888093bb2da456d8b5513b923be5498a0a8d3b0d4c4fa44af91de1a7425749ab8eba258c3ba89aa93bb16a45678ae310d9252656d85a90f1e21221dec3bd0c5521b61f388bd04a61f94424864d16fa2dfc26482d30dba0f2444089e88f3b1e7432a8a128f3b2b6c4df877d07ce21b43ce46698f1e2d54571879b142e21245778af110aa2522279ca7f13ba2b3c27943b987fa19a435383b8942f22f45aa87c5116e133c3e4495391e61d6c46e82610eda2b8c567895304bf097c3dd44f396aa2b6c2d4878f15c622f41f3884909e61f222bdc5990af5216e3a087430ee501265be88ff054604fc02440bd8eba17b405e47b190b6062c3d844a989521652259c8850935114644584b2884f11442134a0194fa2d5456d89bf0b52095c57183e7117a22dc3e4cb5516ba1f2442e8727079228043314a158b86032205ec31d0f4202f2509c7c5116e0f9c3ce47b1936217543d887ba9423095c50249658f222592507c7670e6a283a488c7670e6a2442507c619096d278e39285030e66278a10dc041043528361e4866294171f741e647d188f60e6a219ca7d137e16a442442db8ac22b6c43d8a7d137e2a4c1f387d104a622f413082db0b511026204843289b7094c5c387270f8a22dc1f38b5d0ad22dc426d464b8d4218543254449879e1122227c44f075928264a18260844b0c3c1124a0787e620d2502c7c50e7621223edcae313f624ea3e8c7e50fb51e765ae85690f3a217432687d094070f242644a01862627c63f287bd058e2da24f4c8b70e4e2d7442e494196ba1e7245fc26110930f9c45e87d904a61f6e3268b870fa3132439383c889ef2be427b47838f062e122b4c5690fb51f262b48b768f7b1ef43ed479d8f7a2dda3cdcae915fd1e3e57387c88edb2b9c57f44cb89961e72005c00b0f3917662ec879c8e7f132c3cd468980161e6a326cbc50e7d13e65e2878e87932f141e4442b978e1cfa19ecbc707910cbe3a28766841310ac3b341d583aa0822177c2ef065d09ae04884f883fb1f443b1414b83fa052a07fc33d04d501a630f806880bf03fc02f453b8d121d920a6c161029906ae4f88760810706ac04144658c4e1f12231cacf0f761ffa1bec84908ca118a18cc37d140109ae16f831904d605ca197c32f0ed913be0758764822f045c49a42db90aa27a213dcb6915b609ec3be864d16ba2dc442e8727062613244a082db170614ec5be8b7f09de1e02297c2b10a5d08ae11588be862b0c542ea45a995b616a44dd8ae6937f2b6c3e487c115ce095c56289ec937726fc47b42558cd20cc412a446d921211b4483474f8dba0b4c36d872d11c61d3a1b8c9c50ffe0f341b884d7031e26ea279c64d16fa2dfc57c84ef8dba0b4c440425f9212241c296846d1285095627784f2848f2bbc57889f713f6097a02cc05904aa091a500c46d0849254e53f895293ff276c2a189d893fb008400f88fc93f705a40c387dc93f306440ca87dc93ef005c00c88fc9397272c32649bb91661aaa416c8fd1191152e2a584a688b7013c416444988b611220d3c1a7137527d6145839a9303182c56745ff930217fa25ec6df09791b0e15886c3073527ce1e688f6806b00d404b43338ec6186419949e991fa0f321b8c3cd0ffe0dc44f449f18f4a21ea4f6ca7d138113e63a584f9010527ae3a5865c93d31cb426b49c1934627024f3c94117220b6a06fc0df0eb9279618e82248c430b0c31049e38c3a1c6a4f0c5850fd111ae58288bc88c7118c316846b0f4521ee48b887b0d9d277e37284e08cb7196c49049dd92a623523e7ca7f15161ffc5498acf11ee2ba43e784cf15fa2bfc4ebc65515b62b8a3e8c04b0fa10cce199876293ab1dec4d88570917729f445d44d9805a13623d7c20d0f5d107620e82810a51274e23383c1083927461e98528939f13943ae41198232224a3a4ca7f0e9125be1b4859e8be31ccc2f8420b841e082a069c0d312dd00f603f81070079059e3d681668413075c357820893972b6c13d49c985e20b9a47ec8fd0ec1271e4df867e92cb06ac4c9896493871dd4491860c87e304f41f849a592ee269218ac3150c19270636789bf95162a4a4dec75b00c200aa07cc7ad01f118e63ad80270929040617b82e681f303e4407875e81f3040407188070eb9017e02f820f01f118963b186250c7126ee3488583072d0dee1cd885f06f608f423683ac936f0d8c1af863e936b))) (q (ReplayFast.packedGroup 6 0x1d840de82e1101603940dc832303622c1445e82530fca02cc3bf841704ee01743cb88a281672da45aa88b716ba2dc442e86ef17061d7c248875b04ee017405987970dd90a864ce841684f71d9402a81090622286a0d8c28d037a202c41886c1042e065c0d841e79432284a0dcc909120e22cc296846703720c1c3df819d12d106e645988c70ff21ecc39640998802168a02ac8dd0f2226c403c89650ae21cfc02a8a750e9a23cc3b1803d0caa2da43af8a130eea2b143b28761137225dc5458807172227bc33286170ac2189c58280e312c61cbc0d4871501322b3a0d4cb5511ba1cbc32e89890e76281450b8b7d16fe1dfc36e86db05a61cb447189b4813329f43ff8a9310da1eea032c9b111ba232424d89f9074a200c223405591e61d6c3b1803d0caa2da43af8a130eea2b143b28b550ec226c446e896513721e4403c857112ee06f41708491100e0f644f789910cca0194149881f01ca168c38c8b9112c60bdc3978a8b0f6e0e1438a862703562c140d48b05158a23743c889b100f22594509875f100e27bc4c885710cca00f43b183d900ca168c3db86270caa2a2c4dc877512ee1d8440f89630e5e1c540d58765037a0b84072849105261c6417b8385080603bc5c886b511e61d6c30c8b6902f6015456787ff0ca2259c24087bb0de209e4016857b074a24e404c405596aa06f4072875b00aa281426686ed04ee06b401281f703cd06a64e2860d0ffe2b3c39d8a05142e1bb4316877f108625ea032c75f0eca284c01e87610ec62c144d888dd12ca26e403289c5139a2b143c88079100e27bc4c885710cca12443db8627151623cc3ad87310caa2da43ba8b5512ee038c4b188790c1a127c3ff81ab159e1cec5c88a05142e2df45bf877f0db60b4436e82770e5a02cc41f8416827f165c2f8406580ca2c143b18a13007a2e443af849115162b1446e8791136201e44b28571100e27bc33289b90eea25dc3b2875b01c6258c3978715035605ec07e89910f6e189c34382e10ec206f447987310caa2da45aa83ff010201fc418876f032e1c64183815505ee235c36d82d10be212240d8872d0aea256c3ff8acf140a19a4457860301661d0c3a0830507020df402788e480cb03945828763142600f45c88ac511ba1e444d8807912ca1d7c40389ef132215c433287b70c4e195454589b90eea25dc3b2875b01c6258c3978715035605ec07e8761037a23cc3988b6916aa181c02a8acf0ffe1eec4848907116611b429684670da6019417b86e50dd2118c1d28277035101563ad817b01fa2d545028277137a0152032c4910a7a1b24396885f06a2130202ac6070eb61d7c5be86d30dda04fc02a88c300ca1e5c21186e70e1e032c150812e816706f4059403d942600f454589b111ba25944dc87610eca1d8c50c89ef0ebe1dd44bb81b9103e258c3978715109a1a1c1fe865f03a229d453e8a931252168c5aa8b0515b62b143c88079132215c433287b70c4e06ac3c783e70f4a042414683110ad62e4424887330c3a2da40728a1b107a0d5451189c50c5a1b9437481c9047221e43ec86790e821c1c044869b115a17bc2d4843f117a12cc129827a83a306f451041b991ba26c43b08765158a284c3b18a1913de2e44582803d0ebe15ac545868707fa197c3c8807912ca26442b886650f6e189c0dc8a750f2201e44b285710cca15845b4875f0eea2d544dc897701ca038c41e89630c5a1cbc38a82db14fa10cc1d288ee837f110443341b9942600f43b1868707fa197c426875f0ad622145828b9109221ccc3b08765143227bc4d888dd037a2b143c8807912ca26442b886650f6e189c5458adb16d21d7c3ba876316aa26e44bb80e501c620f44b1862d0e5e1c540d587a509e61e3c3dd8849125223c413085a304ee250c059c02503ee16ea01ecb55160a00f453a88dd0f2226c403c89650ae21d843b28763142628644f78665158a264430b862713721d7c3ba89770eb602cc07189630e5e1c544df83e714fa268c084831111e62e4456d8b691436271430688d5159e16a457188bd04a61f9413d8a8b119227dc4fd84f682e30e0425684a882df100424140b3958a23743c889b100f225943b28a13143227bc4c885710cca00f453a86170c4e23cc3ad8b0517221d7c3ba89b912ee02cc0718962816729d456d8b69158a1d8c5aa88dd0e5e1c5453e89ed137e268c4ee88d50f7622cc236852d117d00f63b0875b04ee23cc5828b910ebe124439987630d0e187446e8791136201e44b285710eca284c50c89ef0cca264456d8775158a2d544dc8977037a0b845128311051a038c084881b101603944b182f305da03c40778a1b0e5e0da40df89c50e2a0c2c167803d073e01fc02e860d0d8a013c53f862713821e3c1f3879701661c0c2d1840303ea05c40dc88e102cd02ce18888f30eb62b6c5b48ac50ec62d5446e83230d922a2c3ff8953117a094c3f2827b1146105c4bd80b3125605bc18681d1056928963b28b0517221d7c46e8791136201e44b28571142628644f7866513221dd456289b912ee038c4b1872f0e2a1b143138a2515151e5e3af849109d2078426f81830f2d2896479875b15b62da4562876316aa23740d587a50f1e254c27988490f762df45bf88b30a5a24aa511c3810ebe15ac2488687107a0d5438789b3097e0e6c1af836f0b9928863af856b0922) (q (ReplayFast.packedGroup 6 0x1c5440389ee82632844024837d07a2112a059c8dd0e5e038c4b1406781c21d7c3b08765007a02f43ba8b69136223744b289b90f2201e42b88977125203e440f89ef1516258c4c886650e5e1edc38a87a50f6205c431489af039206c401e831d01fa05dc474806711fa23743c889b100f225942b889ef0cca26e43af877512ee1d8440f89630e5e1c543d28b9107fa22145828b690eca2d54402898504ae04cc0988a7514fa2a4c1e689bb037e031426688f10f7623245688a11035202cc56341bf863a176c449413381de04ca0d8c0e1151626c446e896513721d7c3b08765007a02f43ba80f913de25dc40f89630e5e1c541c08b6912521e4403c85710cca26443db87a50f6205c431489af036229d453e8a9301fa0c7434585df009e0fc41fe86710e861d0444c837d08b20ae45c88b0516aa261403888fd079a26ec5088acf158e05bc2d181b88363285410e417195161e9440f8963172202f41c0868b07fa03f4582831d15b6261412b87c102aa05dc03388e911fa05c453a81bd026105c63d28b5514fa2a4c1e68433140223fc56783c3158d04c640280fd063a0b8410e826705ce0314078889305e60bb41058043026204ec3c3808b04c627920aac25711ba2a2c1c0868b07fa2214582831d16aa258444c82b90bbe1164316804f00e221241f888fd04c221ec3d48ac70ffe05bc30e86350c36168c478873308621c4c2858966826703c402fc05f0f1102662018098825f268426040e18eb61d843b2803d100a1ca444940cd903e1d7204bc8df0b4500f63b2803d0b250156071875c807b0154188803d0eca04242cf82170432224a02ac765007a0a143b082f10ebe284c3b1861d0d0e015440f856b109a0ff432f809706f207240a780e5070207fc25f883d0361025e07289b111ba25944dc8a130ebe201c4f7877512ee1d843b28763007a015440f89630e5e1c542498a7514fa2a2c549879100f215c433289a317222b144f6838115b6264436286270d0e0ff432f884d0ad62c1404b89b111ba25944dc8a130ebe201c4f7877512ee1d843b28763007a015440f89630e5e1c542498a7514fa2a2c5498b910f2201e42b88665158a27b456d89910d8a189c34383fd0cbe15ac442861d160a0a1417886df0dc2053c0e48239122a1d0c1dc8261142e2b8c56788d5079a1eec3ee81bf11e1025e4d984bf0fba0f3456785a915c6285c41e869880ab2b143af8a13160a1d8c01e805514ea079c32a83d91722207c4b180cd02e203843b28761038a1d6c0778777099a0b5c04b40e18eb61d8413b803d036a015453a89b111ba25944dc8a130ebe201c4f7877512ee1d8c3b2828503ce0f6440f89630e5e1c5453e8a8b152603340b8879100f215c43328ac513da2e444c886170c4e0e0447986870c3a2c1417888b503de1c6401682df0902165425f80e1159e23541e68a1d0f75038628587350ec61954479875b158a1cec50b85a3029a1dfc38980cb064208443ad827701fa09fc0a58133025e05dc0aa804f0e560382108c9c50c1a0192066ca13158a015453a87610ec600f43b2828503ce0f6440f8963172219543ad8b0505e20b940a781c501ca03bc44984cd012f26c446e896513721d7c40389ef0eea25dc397871514fa2a2c54988f30eb61d8413b805d012e2b3c1e68371153e05ec12f40978eb61d8413b81b5039223743c889b100f225942b8875f100e27bc33289b90eea25dc397871513da264430b862711e61d94142873b142e1dfc10887bb0c1a22cc29689c5058618840bd833511da068c04b80cd02c600b41cc8389000a168c3f485e9080e1cb2108c8f30eb62324108806484bf075c04b4211953e08444e241e792ee26c43b087650ebe284c3ba803d058e2c1440389ef11ba1e4403c89650ae219943ad88f300aa2b144c88a750c2e189c56d8b91103e258c4dc872f0e2a2a2c53a8a7d158a237454981e715c62b3c46a83cd13ea1eea108c17b03ae12520f3cac513da1d8c5aa88dd0eda285c45e8aef15e221543ce866b0d56097c46440558ec2124c01ec763007a186402a81e70d661ad416086870d421c041de88f883cf284c02a8763007a21341c1868707fa197c0dcc75f0ad618644ba80e50b6e1a4441e85e9080e06c6325839a81671a4c32f838116fa2dfc31686d909d2114c1c3858b0fd610841d685590ae60fb202ac0b30d6a0154381803d0ec60f6447a85a281670154479875b007a1cc43b1865516d21d7c5098775158a1d945aa8761136223744b289b90f2201e42b8897703ce27bc07189910cca258c39787150d8a189c13d89c50922183453f87ff1516268c4e08acf0f9e1cec5c880b300fe2c140d888bd14ea094c03287e5042102ce509875f0eca00f43ad8b910ec619544d888dd12ca26e40f389ef0eea25dc07189630e5e1c543c880790ae2199456288f304f627143068a7f13821ffc567873b13221b143138b5513461f3c5458b690ec202cc53a80650efe22c412987e5160a06e2108c77f03732b143b18b5511ba22dc5ae8b7110ba1bbc5c1878316fa2dfc36e82d30db6238c396895f042102ce509875f0eca00f43ad805517221d8c32a89b111ba25944dc81e713de1dd44bb80e312c61cbc38a879100f215c43328ac511e609ec4e2860d14fe270424887ff159e1cec4c886c50c4e2d544d187cf15160a34188873116d2) (ReplayFast.packedGroup 6 0x74413d86ff0e061c1c38286f506861a2c075875f03fe039407780f105821a2c1c0828d050e0d9c3878777040a0a82160c85f00ce0aae3ae83810ab60a3431d8311025d0a861b7835f10690a460718764850f14f449a8763078e08520b0c03d03a209ec382875b0f1a207c3ae816103a209ec381803d101e16e42db84790ebd058640f875d070200f42ad875b050e062c0b0428783a21d6c01e881f0eba1d9413d87050f1a1c0c34585cf07820e6c2c0896d105d09fe1e0842684f71d940e88343081507460e8876084cf1c2402c85a284bf0f4c29a852884bb1d8c34983328483140c399824110c908f64f088da830b0ffc1fe818483a3074401e825d0eba204c11e809913c509760718764847b1d941a0840a83a31d8c3b287c303a108e6248856b0a5d0746345803d04ba097c1338763061e1d94146803d04be140c12e8239068227bc345868501c6039407580ef01e21d744bb82130ab60e0435188610e7207fc0e884030132123423c85bd0b021c6c1cd885f0b6a04bc28e81a3047a20d2133c81f0eba156c1c081e7091a1a420e8cac714ea23743c8895910022754332875d0eea258c397874b09e227b44e285390996135430b86270d0a140c3458b050d1a19cc33a86fb0e122b6c5c8833708f22da41fc88f303a1098e21f85ee84bf1d941a08763041a104212ec76501d61d7a11cc03d09fa10142aa82390fea207c3ae423989de1d7a108c2ed05ba0b9a0ffc3c10a6a10720a7c75d0702156c06e80e5029e117c25d84230d220d9c15889d10735079e1dd85e683a32d543b182570f820f9c13088bd04a61f9453a8a7d138a2b1c46e8a8b15260dc4567891f15c6181426d878116fa2dfc3a7877c837f1dfc4bf41b984ae1cea0d8c2570f8906a62a1884e82ef018c29241718eb61a8440e416f8af61d8a003c2c9000e1e8a0b5c6bf0dae253c35f41618d1618020adc2e10c4105561fe86a70ee504fe53e8acf11c60972099c6a10c522222098c0eb0ec903b6075876481932b8c062c9f7127502ee4ec89db0ea2228c2a483ec807b00f4075876481131d940de87928103020431c4065941222f202fc21d018a019a01ec7650f5a00f202cc1570272100c32840498eb605ec402872100cd010e0b0850b024d00f646e8791136201e44b2875f0ec21d9401e8049011202ec143806501f227bc4c885710cca14ec53a861713721dd44bb881f12c61cbc38a8a7d1346271c5c880fd110a0c745828a8b026223c406488d500b21d7c3b08765007a012405d808907021a2c1438065050a0bc431483790392053c17382df05ba03c407780fd05e20c740da805f0f12056c0218009019a282a02cc805130a0cd44498a010086083c56883f100b220b2066c14b0889019602487610a7626c446e896513721d7c3b2803d01761dd440389ef12ee0334076871514ea29f44e28285103e258c49788d50f2201e42b8866513221b144d189c7172223c41c0808905e22c14545806515a204cc5828a7d134607240e381c5122a1a8408b8a008267053c07881331402201408b41338ad60ff431483db017a0d1c22585b307ee106c26340cd8ec21d94098803c81931d7c3ba880702e102ee071875c81131d6c01e87650ec203bc078806680931d942c9803d0ebe012405d8657017a095c56d8a8b110a26c446e8965137227144e68b0516d21d945aa87610f2201e42b88977019a1dd440389ef1722207c4c8866512c621e43db849f0f4a1ec43e083e702662d54582875f009202ec32b80bd15b61d8446e8791136201e44b285710eca00f4066880713de19944c887b7137227144e6881f10f2127c54587a50f62095c3e083e712c62e443ba88050ad60ff444284910e662da44bb80c90516074453a8a7d152602242d488bd04a61f9409f8729133d04fe478892f00ca272c5ae885d16e21bbc5c187830c5a23fc3c089fb08a104ce09888f1125e29fc3ff89bb0b52252445e87c90542272a098c8050e52224a070c75f0ad612442f08387128d0326285870d0e0e194205ec68b0c5226ac348837881771d9401e8761100a1d6c39488928167100c200809900e304fc1cb40678e521e22024cb0516d200f43b28b550ec226c446e896513721e4403c85710e7e25dc3af80fd017a1dd4070888507fa019c149828d051e0a44059865d095e04cc26886c501f22e4454587a50f62012433887430e8201c40bb869511e205c453f87ff137604c431489af07021a2c1fe8acf158e0f0c42681b880e31d9401e80bd01c20ff444c845900e203f401e831d0ec21d9405e875f136223744b289b912ee019c059813307021a2c07085df009e0fc41fe80490ce21d0c3a0889906fa0ae431489af0e621e4403c85710eea1974257873f09a21b1454587a50f622e443e9828d05262c145b48b5511fa02ec34585df009e0c740d085c301920aac48687f902d61b2c2c8860101ca0d3a05dca7514fa2a4c1e689bb14222b3c563816f037101263b089b111ba1e4403c89650ae21d7c3b2803d017a1dd44dc897700ce0a3c14880b30cba12bc39f84d102661b140708a8b0f4a1ec407c89ef172224a4345828d07fa221407e8b0516d22d5456d82570f8202ec0bb869511e205c453f87ff137616a44a4872700922b8c32f883881770e0434580fd0bbe055402780ba82e327bc4bb88dd0c36038c4b141338eea))))) (q (q (q (ReplayFast.packedGroup 6 0x186277875e804f0ff4013405b95b6095c13040498c721e22013c0290f6a18e401e8061004e028c4358459084900a601481210ece1d142028049007a155425a87fa809313bc3af4029807a1d8402481210ece00a4314868b00e202cc098875d0ab60e043b2881303ce1d8c246869101d21d0c02d87670eba1d942ad868b05720e040f3841f091a1a44314828505e226bc33c875b04f205ec03f84ad114e2184226802d07361e7c17381c501de224c266862e80ff1d9c3ae848d0e6218a42d183970fd222440d1885f02661c4c28780e50985016e076875b02f619e413c805b114e00b40778805029d016e3b386290d161d742ad838103ce1234348867904f21d6c1cb80011122016c03f889280b71d6c0bd875d0ab60ae4072889310c2016c1cd83190139053e266885081db1a2c2ad838103ce0ebc49485a301d904ce19080e5025d03a63b3862901d104c6071876481db1cc445482ab1122165c0b586ca816701c402481210ece00a431483fd0eb6207c076876480e31d7c075876480931d84090876700521cd428180dd0c521a2c098825f016605543ae855b07020ebc454841f091a1a440c287430cf21a5c03881210ece00a4059868b01ba04c40aa875d091a1a44024855b0702107c2818735075e0614462804f04f61d9414282f1029e071c0e280ef1126082c167407180e212b4226886107360d9c36f813280e31d9c28185a300e216942d386e50a321dcc1ac888680e3168c03841858eba1d9c31484b709fe19f438f851d095a16720aac0e30ec904ce41986490a5102ce090876700521cd4281813104be02f447989ef14ea271446e87910a72132c26a80dd0c52100c3b28b9102661d744b1827b12b20ebc3ba88010ef6199430b809901d2123448885a50b4e11e458287430fd22b1c44880eb0346189c42f82a112ee1cbc13584f114fa27b40d88185050a02cc54586e5152611bc1b884d7159e23240aa418586421d741c0855b01ca04ba0aac1b9037e0a02099c0e30ec904c63af80eb0ec903a63b3805909fd02f63b387350a06037434583fd10460f6c40f81310eba1d7c2ad8381075e22a415c89990a5224a42ee81330a6e1b7c3a18454809304843b380290eb6037409880bd0ebd00a63b0820502421d9c12e875d02aa00a40c288190eca03a407688130ec603bc02441858242081412e87670eba0554014868b0ab60e040f381850eca12341078767080602642de87331235083e409841f0ec6013c402865111420b3c44941858ebe061411c8765100a0ac2076c68b0eba156c1c081e7091a1a44030827702f60ffc201809910a2011c1cb80e5005a274c000858110c2224c1bd804f078e0b3c107876281d303b43af402980c209dc345875d0ab60e040f3876707fa1fc44548763086211643b28805005225b42db8914805305ec3af80e900521334051415582421d9c12e875d0d16156c1c081e7075e1d6c1fe882304fe22a422b82c110321d0c164896d12521acc2db85810bba1afc42f816b0dbe121c23f881702a90b263b280eb0ebd0b0612e875d0eb60ff4454855b04fe208c09087670d160e040f383af058225b449486b30c62177448d86df0cb10b0649687648563252c3af42ab8d16156c1c081e712d90a0645e85770f910976071876484731a2c3b38763078e1874392887f0fbe1282102c1210ece08e412e827b04ae0a043a188190d161d742ad838103ce0ebc2818adb0e6612343488b05052223cc0ff85a30b4a1c94563808283ff156c1c0868b03fe079c20188a90cf208141c586df106612c4422852881071a2c3ae855b0702079c3b3848d0d22140c5c889ef11ba1e444ac88010ef619943b283af12c614e44e285a3072e169c2c082a1056213c4041872d055611ba158c9ef14ea23743c884cb09aa185c3138a7d13da098450b8ae3159e0f345498a8a85571b441db42a1892227ec2c4856311a50a46345855b0702079c24686910a060ff42f78915085a22a213dc68b0eba156c1c081e70a061d8c3b483c70e4a161c2c283770c4620ac23c832710c209ea140c761024208e412e82810ece1a2c3ae855b0702079c3b28503091a0a1c1ce892906ee1d6c027805911420b3c0778788850f26543b342818d161d742ad838103ce1d9c28187630ed20f1c39285af0b0e16141bb8623105617ec193827b8dce1b0a12ec0e30ec908261c0855b0ece1ccc281868b0b4a246c39186310c6616c423c83770d22100c1b5851911520814443838b0dbe15b42b1820884731d7c0758764840b10941b387fd056214a414083df07360f841ab86ad0721074645b8785037d05860c88503047104860b081d104f61c1437a803d0eca04843a0874301d603943af89850d161d743b184a505560f1c2c384eb09ce198439e41218eca05840e8827b0e0a00f44c28121094905863b082050eca074401e827b02c214cc383855b08fe125c3b1880504821d6c3948892840b207c3ae416182c20744434875d070200f42ad827b0e0620543af85b10d16079c34841618ec2081401e82910eba1d940b081d104f61bfc381870701ba039407580ef01e21d7c12f85b1007a1a2c3ae855b051a074413d86ff0e061c141a1836904ba13a441385b505560b94065830f0f120ab416781a3009e0ddc3f4425d84ba0e6c49a82a0840b1d8401e82910eba0e042ad876502c2) (ReplayFast.packedGroup 6 0x2c4b183ef0ebe1d743ba85f9100227543a685930e8a27bc332861715b601445628a8b0ac220643a0874300561c940608917029e140c39987c70d061db445e808915de215412a80b511fe0a5431d83810ab60c44072812e81132d545828a75052225dc29c89c50016258c1f7875f0eba1dd42fc880113aa1d342c9874513de199430b8adb00a22b14545856110321d043a1802b0e4a1d840608917029e0f9c3b688bd0e660d1434188b701121c0c05f875b021e18ec14e8892833f0ca40cf41d7891a140c34183bf04d625b434881d684432c1445b8b0514ea0a444bb8539138a002c4b183ef0ebe1d743ba85f9100227543a689ef0cca185c56d8ac50ac2245c0a783e704c222f40448329033d082e3af875d091a140c4e2808b11e623c41df826307fa259a0cfc109108e086410b889281831ccc2818aa101820fcc48c852880a3164c1a288190e821d0c0cf87030dfe1d84148875d00a2201405f80b70eb5075e2c28a06833f1d840cf802b100a075c1cf889283af1c942d285a3073a1b8a0cfc75d0ec20a443af802b0e4a169435981170eb625e44028892822f0efc4b6402b8eca00ac3b040ff95b6095c499402b80561d8c402803b112500ae2c9876100561bfc38187430e8220641a28291103e1d743b1880500a202fc05b875a818327e43ee82a10dae0eda05fc75f0b62140c120865702c209ac070825112da1a44298853707e61b9426284d30b021dcc1cd8461044102de07880ef131d0146402899b022d00ae3b087630e861d0440c802b00a21d6c07880ef00cd022e4d289770ebe1d744b18775124624c2028c291103e140c3af826b07e614dc0b086570ad61ccc3ae848d12da1a44359858104ba0944070885f049e1f8436f84d3089d00ae148881f0ebe1d743b1880501e203bc449839f052e1d8c4028893073e03bc35480f10416039440f875d05e20a1440c80ff068a0a4419086f1033e09443ad808b05ae201407786a9112606d414280ff0eb609dc4bc805d02b2011c13882ef0eb200ac02880a9057e02dc0eb80bf018223b41758996811709dc4bc805d0e320564023827105ba0bbc054808b0ee20c9412642978b4a1acc4b680670eb509463af848d0d22140c2b5896d04d620f412842958eca0f9c094429181d61d92143c73b13ae1e6a04bcb690eca18b434c809685030a4c2d2427f8c3a253213dc7670162141c340426b8ad6221a12ec75d0ece140c32b89290ad625b424885a3110e16042d285110a2a234c1bf84b881631d9c30e80b084a71d1c3428650837f1d9c49481be8457217c110c37f075906fe32b8286812f098404b407f92520e5a01ec1a3060d009e3b080270eca06fc40287291125009e01e80270ece1d8c3928687103e01bc03f875c837f1d9407581be843b0a4c17341bf807a06fc3ad80270ece1d7c4c5868b1252173c2d1851f0b4904a612987bd025106fe3ae80e30ec903de07b820f12e101fe03f81be841f27f44fc81dd0629025e3ec8096837f1d8c3b387250b4a083c2d141a1829e2b8c13083e7116e22c4044c9410111025e0b588bd012e198a094c1b1037e2832044c09901120b1c5b440898ad2022204cc9510fca05ac26483c9038e2d54429409784ba0f22044c16b0362280a013c7650682009c3b0808902121d9414680970ec611c43af820d004e1d840de82e10622102c49a80e503421d6c08086570ad6237c2d18955060200f204bc76501d604243af8687004e1d840dd8765037a0b8414683110816187410e80e50e661244080803d078e156c04187250f96140c04c82ad052e14ec0788893019604a41b4839f0d860b3c29e80970eb50876485875c83431d941468763004e068410682e106ba1ca401e821d052e04a40e180f10456088212fc92109f608e212ec253036108ee24c8688847327ac32d89a7093d07764fe89f7107d04ce56d82570ec21d4c099409983ba026426f406182f60182117c749130106ee14a821703750556098884b02a9083e3b18687078e187c31e82150ab60f1c280820f08fe14cc290420f8d0e1004117856e8413153436b84a6840b0b1c5b48852832b1b343f1876a82c305a40b0418b8316065432540438ece055c02141ff934a21bc2ff41e797120c4a0e3cb8912d506fe5c384f883632e1c4b54185972210aa0b5cb910c99057e4ae878e82ab19fc3c7414f8c4e1e3a099c95d0f8104c633f87c48243182c47b411d8c162b42089c3cd15a1044625e875c81db11243ad40e991261d9205ec403114902ce3a883ed126d028e04988f2813308ec2a040838a0614cc42b40818ece1c942818a0e80ff0dd4408407189ce13ac3304029823e047415640278ec2009c0848028804f009c01e87670e4a207c3ae881300df1d9c04c85a480c302043ad40498afe19143218528804f009c3b2403588060dca013c027021200a2013c02701fa00a2013c02901e201bc01e8027017a1d6c0338762804f1d8c030802715b61d8c12b8ac7007a1fdc07187670eba201c1c0868b0ab6079c2468691052223cc1d7873300c209dc4028b050052042c01a88190e8607fc04140358eba0e04345803d0ab6079c3b3848d0d220a44014810b04120a1c04c88a7005a224c0ac815f0069009e13b88050d1600a43da8111022620ec26680270091018603080fd005101863ad8767007a0184148881f0eb9)) (q (ReplayFast.packedGroup 6 0xc24067875b041a06640648026841b0c4401382330445082e067875b0e0e1c0c1a080270ebe039410487ab051a1ccc0f8895702021d840e280c8819f1d7c104862913561a444d7406d804e03c4314828d0ebe0824170806d004e0434084800b051a0c4406782e1068201543af80e504121eac399820b0ec2124404085b309c213b4011820d03c21d7c2488733000a067434e82b50e160b44364420d87320e8c1aa870304cd01b63ad89ab041a1c1c28686810ec601b405c420d804e1d7c10483410f5612441f4420b82120d0407780f1062225ba086c74500aa1d7c08685670a1210142ab8550841304241a080f101de0cb41468926840b15f40f440a7814e1d6a0f8c0ef01e2042414c834106520da442341eb82ce03bc3544083880a0ff4041402f8efe00ba0f3c859033d01c63af864f00e2277c20640a7814e227207bc9b101ed077e3af809107f223ca01bc05b006d07460e88764838f00a40e387110642218a0e8c1d10ebe1dd4071875c83af12442b583cf0a49037e014875d0bda0c743d080de816f01dc05b41d181d61d920e3c76702161ccc35241bf8c521d9a0b0c26f130d022e462808b02c1067e4d8819e82e305c421741b181961ee20cfc93b041e01820c4c33b0b1e1e9c4e7417b90be0e6c24389a882c3060c2a785ac824b0ce432940cf819e031c3df410d895601543b240d581aa0434092877081831b8c44d8394812302443af89770eea03020afc7610eb609dc01982ff073104fe0828608825f060c2b38166819f033c2fa411f830605ec4434119836208140e34117832e07c208aca8b027d02164bb80850ebd01b61fa806d042503764a888530ad20372008c05b002103ee0e880fe81bb06c40f38b8313ce02fe26488c50755004642c8adb002102d60bc818880c324fc02fc22f120224ea020c2110ec900a63b282910ebe018400587450aa62232008c0dd030e00da005c00b00521d8402f820d0eca09a40dd811911261ebc03d8041002208c4112405f80161d943b080b50052018429d805f005203ec3b0405f817e03c408a805e817f0a443ae8061017e1d6a08ac2690502086c3b740fb8eca00ec402883081f325e444940b581c61d92058cac5122e1d8c0aa893b00920a5432a87ec805300a4148875f0ad61d8c1df80610a061874392876500160b843b0853b0e6612440b087c701ca020450f4029805202d43ae402980161d9417082910ebe03e43ad807700c21d8c30e87250a060a0424880b1010203943a0874302da1a1c1e3863b042a18f403884e1030600a40b340f98ec2002c3b2875b037603260878892816b038c3b240858eba258c4e1408184920402030c5930ec9008e0538022806f2b6c562876304c21db406489428047008c0fb803680a313b4270400b80c20144148875f0016154a030c81f0eb901463b280b50ec601443b3861d010a002c058850504f625f43ad40518eca03e4148800b016a1d8c04080850b260d043af876100c201444f140f981c61d72042c0b50ec6021400587670a0602c2032c06513f60122042c0850ec9037656289ed10b20226562876304c21db43ed8698810b164c28180b50ec61874392834100160a443af89e30d66038c3ae81170eb601dc3b085ad021e03c4077818311260a7c443851b0335020605a8763001602043b280e3011202d43b18341010a1d72044c0b50ec6164c1a0868305221d7c36a875b103e01dc04440c1924608e205bc40f0ce21d6a05ac7610eca02d401d8805112502d63b280e30eca1eb405a82910ebe1d7424685030eca002c060875d016a0a44106830f0212167c05f875b0ec21d9440280b6818306fc3ad8761100a1ca444940bf8e661d7c248848d0a060ebc494802b0b7a168c07086e9017d02d62c98764811715ac475406f85e206d40f5402b8ad60f92005c7650182002c3a285928017002c06e802b00de164c3a1874110320a443af80b5118a002c146808a816b02d42db8116816b1d7c49487250d0602d42d240dd92fa1d6a060c0e30eb901960aa8adb00920a544fb8064816b1d7c272847f090e082424686b30b4621cc2048679087210f434d845d0dca1adc2a587728117045407880ef06222252042c2910ebe0214045897d0eb5022e24686150d0625d4045848d0c2a1a0c4ba83d713c225b2045c507047902163b3828d01f6086410b889280df1d94015829100161d7c07c80e30eba164c40c808500de25f43ad406f8ebe045c35980e500dd02160b0808392fa1d6a030c75b00c201dc0bd87d5048603bc44780850b5501be3af81170ad616dc2c1883d07350146359811680171d94071800a80932b6c4f9815f052a22f402d876d158a24f2005c2910b26014401588190016140c392875f0eba0f1c04184a501ba156c0b780490b0a20ac03740898a0616b40c180e510ca221c199851300df145c2da400b96aa29d414885390ebe1d742c9874513de2b6c0288ac50056206410589210e821d0c0eb875b00ee140c39287330f8e12441a286831516002c060885912762b8c110816d033e169435e86b9076e220434c837f0c76156c03788e70852047c46c81de80170a443af875d00a2164c40c87410e8600ac39280c115162b6c399874513de2b1429c89c514ea002c571893b10b2248404588f3077e24a42d180be80172da45aa8b0514ea0a444bb8539138a) (q (ReplayFast.packedGroup 6 0x25a032c20f00c90126107804884a7083c129424f841e093a135c20f04d61d9a131c20f04c61d9a02cc20f00b21d9a021c20f008509061078240847f083c11f423d841e08f2119c20f0465058e10781628463083c118428d841e15e2112c20f0449088e1078222850f083c27a414d841e053210fc20f043d086e107821a8503083c3084219841e086210bc20f042d085610782148427083c1094127841e049a108c20f0421082e107820a8413083c10441fd841e07f20cfc20f033e090c37b41f1841e07c213fc20f0d4906d610781b484f7083c3cc419b841e066a087c20f021d0436107810c8213083c08440dd841e0372137c20f0fcd035e10780d6837f083c0df40d5841e0352067c20f019d032610780c8816f083c05b4095841e0252049c20f012502b610780ad0ecd09a610787128117083c0454087841e021a12fc20f10321d9a123c20f065d088610784b680ff083c03f4113821603f429140fb919203ec0898ac511a1055618f8026823b055410240fb823a03ea02ac9b1012227b402a81b8830b2b6c3b18ac51286191a099c963136225dc24c85710cca2b6c04889230f4a27ac0998ac5029f26240a7405193260fbc0718962804b26b44c440178ec2009400b8027030a008c17b805080df01bc3b0420f84421d920dcc28703721d8a0f3c9b11052097c0f34121936227cc1078120812302443ae406d850a0cd4036411981d61d92005cb55128227c408c800a81ef2b6c11c885915c6234407b88b7048e232211cc9b10472079a133cadb113e0982044cadb00b6022212ec57d028e040a114c0210032148c292810b0451095e0a7884b08c903ee57180fa840b2b1c3b1825708c902e623e80b9004d06163b081bd040905ae071875c8017002c0c2816a84031a2c100418983121d7a129c2530ecd030601480c0825304a43b24251901a1d92127c27f0ecd06560ca875e806b16e401a424d8526093206fc0df004d02d60b680b4827f00a409f405f80be1d82030c0610ec107ee01485e481b700a44d880790932036c4bb40bf8ae226440fd409192c60242005c00b017d093617b8718805300a4013400b8792002c19e424990b61d9a121c7330ecd06160058184848324543b3423f8c4a1d9a11ec8070ecd08ce3f9876682c7058c3b34231909a1d9a112c6770ecd088e17e87668443002c2c9414d829a1d9a10fc8770ecd086e3f4876684330f643b342178fae1d9a10ac87d0ecd084e4558766842316cc3b3420b8c461d9a104c8870ecd07f61a4876683e317bc3b341bb8c6e1d9a0dac6570ecd067e3468766833717ac3b3410f8bfa1d9a086c5e90ecd0426318876681bb1acc3b340d78e3a1d9a06ac6330ecd033e380876681931bcc3b340b78a161d9a04ac50d0ecd024e30e876681171d0c3b340878e821d9a03fc3a10ecd01d635a876680db0bc40da82c30579015649d8859151500ae0138029020e0ea2005c00b0ec9004e03a8086801703ac3b082090ebe12443998027021a0d0406787ab00aa143429180630a5600ac00980c901e203bc1b4831100160a3413b81c5014e069404585cb11710156086802700da004c06489ef041225dc00589b1093201540848341019e038c4b183ef13262754332899102da03bc078875f01ca1eac0f8849116d22b6c1888b0516aa271406a810d004e004c08780c9068205b406780ef01e2002c02a875f01ca16b410487ab03e2025404987170ec20bdc033807f0766013c21b80b681ab23cc49180910d8a1d8454582770376071414e81ad0f4a29d403388fb10b2022c3b18ac509d213940cf86cf006e04b434c8ae3029e22f415288b707ce2df406e408b8682009c025876300261a0c30e804f019201543af80cf01ca08243d581f109221ccc13b81c5053a06b447d81a3033613a427284dd0df20d8c41b4013821a0d04013816d019e03c40778369001601543af80e504121eac0f883110e661d6c32b883d0ec224a42d1801311261e2403f829f00021d8c02781a301161a0c1b184dc802712443998013007e1de445c80630946178c37e80530351033e0f8810d004e002c02a816d02121d7c1048077081e01f403d875b0cae1d84489807f009e02de3b1861d0ebe195c39989290d06168c4db808b02ca1a3437a855c81171d7c32b85a30ad61244399882b0bd20e5c41e828b0fa101fe1888109025a030406580011056053403f406d804e1d7c104806d00ee02dc3ad8707011612441f4406d804e1d7c10483410f5601b424885b280db04341a080270b5a0c440b6810900160a3410582dd05be033c10b830901ae1d840678001021a0424013820b00161d7c1048683041a1d6c0fe820b05be04341a080270b5a0a341888109019e085c18482dd01aa1a0c13980cf042e04241a0802704160b5c14681a506220c2400082d505ca01b43af82090f56015414e823f034600c41f185cb0bd2221a0fec2a90539035e18887630096243c0cc821f01aa035c0fe420d8c5226ac48240cf804e033c064875a8417009c1a0875f01ca1eac188828d019e1d6c105820d0ec20844077876101e2033c033875a842308443af802700aa07c4341834101ca08243d5828d034603240e2810103c21dac2cc85c50dfa1be44604211855a032c0a688ab019200040e28397020206ce0d983b2841b0a341888341021203bc07887630426) (ReplayFast.packedGroup 6 0x42c0018761037a03ac3af80150172090c111822106420b840cb830705ce0bcc021805d04ee00f43a380a08153009c055858d01520b3435882cb04ca05ca079c0b90e8e259c03481b5091d02ce05c824300ea01fc13480cb01e5029e03481b5124901763c58026807b009c03b80b900820b340218263013a018c3a38201041e06ea019c0b902ad00ae05b8095021a161410d4003804e03c401986e302da00a403b819d005623140778395007e1d541cf80eb0ebe2474072812f119e27144d880e312c60fbc4c98829010e022c4f78111024a127c0138a8b14ea2164075875f00ee0054015891d01e200cc371819d118a03bc1ca839f005200fc08889c51362038c4b183ef132620a44f789770932275433285610ec203e4562898904ee05b43aa805d01ca04bc11d84d50c2e2d54043808b160a000c013827714ea01dc12189fd13ee0774471858d113e1754242822f0165000e0138b0516aa095c1f3819d13de1a0c53a893b037222f400588d1119217544ed89ff1116210c12d8549065606840738adb007a000c053818b114504963af80291362090c4e2808511e6090434d8441087e163c1f585490bed044601380b902da00a412185b90b6e1a44137810d00fe06c413440b395b6068201ec285111624dc16180b30ba600f441a4033806607143b04033804e2c145aa8015033a27bc53a8029136203ac4bb823b09aa126403b802b123a03c4071896307de264c4ea86650c2e1d840848ac5138a20a454585611312095c1f3828f008206b413b88c50ebe04440c1856b006623cc0af82ff113e1b4c0428091124627f40d2819310b2079c05881b903422da445e806b0c420bbc005827105be23440a485d6822303ac3af8491160a2d5400a819d13de29d401489b112ee08ec26a84990056247407880e312c60fbc4c989d50cca185c3b08109158a27144148a8b0ac226240d6827701ca0004043808b118a02e447d825509d213944718111016e0254064810d0d22077c42c893b034205bc56d4111804e03ac3af8077002a00ac48e876104ee06b4072849111f6139414788c50d06090c0cd828b10be00142c3858d00ae0bdc38781ef0c260e042e6405780c61d7c24883b309b2011e21d809e80570054075802b0ebe02e40218047036a1a02023c19d13de00a44d888f301c60242015c027033a27bc53a8029136203ac4bb823b09aa126400a812513aa199430b80f11176044442a804502ea04c40138b0502a2009c0148111008a29d40ce89ef136203ac4bb8499002a04944ea866501e205b401589ed158a056c3b0402b804e0594479811100ae029444580eb033a27bc53a80f100ee00a44d889c503721d8454582770212011c42c86af158a05e40c0893b045e2a7c5508203040e17540ea81db0d620214171802b06c9054645e80f1033a27bc01480eb002a0444022816500ae0294445885514ea2d543af868300ee02e40b6824307ce002c0218491116e0544013816d02b61d820a8cac50ec2011c0c181bf04221a4433d864902a106fe47980291362271456d8ae3045e17540718084826304c4545885882a3044c0a8852482eb009c53a816d13da2b140ad876082cb03ac00a875f0d0602e412187570b7216dc086827f036a09ba088c0eb002a1d7c0ba80e301ca23f401489b101d625dc00a81250ebe03c44e288f3010a258c47989230eba29d40ce89ef005226c424c89d50cca22ec5aa823b09aa185c58280b903a227143b08a8b02122164562829713e624ec1f381b9117a002c46880f71192175402c821913b2276c3a8854902220594137828c8223009c3ae838100b21a0c34882130b2a19ec20c86e10d3e1a5c0884187917a002a0bac68301721d5c2dc85b7021a055e0da8126824b1d7c34180b904862694479856b046208941fe8681087e04940cf4109804e05b4025815a80cf06d4106401582121d8c00a8765001e019c3b041098ec61ca44498764802b009c3b28763002a041407c40e7960a2da414840df850a272205cc157005226c44bb8499033a27bc05c86650ae2269447881870ec103560858208817302e4049876301be1d9205cc0930ec606fc14e805b033a27bc01489b102ae25dc11d83fb01721d8401380930ec6012c3b2816d01e2056a05cc0b90f6e081205cc0930172009c01489b102ae23c43af875b0ad6042406a882b160a024c3b1804b0eca2b1c0df819d13de05b41218a751252043413d831d091614ac0958761100a0454048817501ce1b8a14fc19d13de00a44d8823b07f61eda08ac8bd0aee002c07f826f08f6045214ec0930172055c0498ac7033a27bc01489b1138a29d44f6829d01262b1c53a89ed0ec200a40ce89ef136227140c388291242077448b856115150a7647889a5105224840ee891713d1061e013815712ee024c3b1804b0eca05b40e885f907de258c073815a82af03ac3b2413982ba04e40ab838d112e2232044c0e30eb900de01b8187011108f618d8172833b203c3af823d0eca038c3ae415b827e019a00fc1b504dd006e00f801b033a056a123c027118a091c44142998cf200b44a2429793e6047214ac20f0b4102e610780b88343083c0d04075841e01d2106c20f041a1d9a0e3c20f038d092610782488487083c121411f841e047c3b340b1841e02c2148c20f0529026610780988253083c0944097841e)))) (q (q (ReplayFast.packedGroup 6 0x6040bc80030ec21fdc097805905c205ac014801b06360c5c0de89ef100626c44e288c501ca0144414892100260a4c12680cf0082066c307877104e6015a009c7610eca038c0bc801b062e0c6c0c081f3000614ec5b4831d00b2006400e86d316aa06f43a9819d13de2c144e280291362000c40185d912ee12644c6866509a21edc54587a50eca1fdc058893f0baa021405180128047009c3b2819d00ee05b40b3817900360c5c18d8761030207cc3fb812f09220164170816b037a0c8405c82430502088414980dd012a0104040810d1056183c3b8826509b2237c1398283013e08b40f6401b804e00a400180c7138a26c440185d900ba25dc24c898d033a27bc33284d10f6e1d943b087f7151600f405c816d04862d540118ac5123a01cc47989a5105224840d582570036009c01e89c5005226c400188030bb201744bb8499131a06744f7866509a21edc0118ac5151601cc47989a5105224840d5825700ee1d9403488c5010e022c5aa8019003a1b4c06387f709220e9405c816d0486013c01f8869010a175403081b9099e00bc3b280f105c220c43b78116805f29d4044868302d21a640468563025e042c449802f07a62b6c58281a0805f149c2a283030b1218fc46481a3005e0a24073408d804e02e4014824304522104064828a8037030c069812b021614a400d88690f7e0abc4b1808514ea068c49185d50d06079c0dc84cf011209f415b863e81130e943ee8a8b14ea2324017800b160a2342039c0270eca01a4077891d010e022c01180290006031c3b087f70922017413b80b9048615ac0da8229079e10ec2f086e5125209bc037804f007e1ddc0748001035a039408688fb04d609a442f84e7071e11a43b9406f804e05b401480c302560352034c0270052000c06387650fee124401e80b90486010c034856b036a08a421a843f0d22085a034c0270052000c3b280b902da090c0348223051e030c01f889280d306744f780290006200c4e289b100ba23cc4d2882912421d94034806f11e600a44d889c501c60212037c5d50052000c1628b69007a27144d888030bb201744bb8499131a06744f7866509a21edc0118ac5151606ac12b8b550032007436980610372133c0948b05117901a601380030eca022401e89c5005226c440185d900ba25dc24c898d033a27bc33284d10f6e008c5628a8b134a20a449081ab04ae2d5406387610fee12441d28077017205b412187bf05660abc2218a7505ca068c4b1868307c6248c0f381b9099e01a4085810d018604bc02782290c7e0adc1b6406992ee269434183e30172049c582819d13de00a40018803138a26c424c898d0cca20a449081ab14ea258c49181e70372074445e800b043203da02ec0eb0ec901660758764808f1d9417880ad05360b9a022c027028a02d201ec0230ec5006e083801a8047009c014800302da012c06980c70186041c3b2801b0eca157c449401b81e21dba001c0030ec9005e013826d04790056013875f00ee090c17382f703b2076c24883dd02261784031804680271d841218277092216ea002c027005205b412e4003800a004c01180030ec207e40374013804e03bc001816d038207340e781c3007e006c0094005800600140de8760800b2d5407280eb0006008c2e0816b0ebe12442e385c901e200543b08005021207e402280e501d61d7c2488023007a060c0f18ac5005226c44bb8499033a27bc0e880e312c60fbc2fc80bf1516275433289c51052000c0b58b05002e0614376893701ce248445e81ab0ebe005c133404582c600ac05b80b90486094c3a380bd019e0a62011c005012a02dc01e818301d6000c00a82e100460a4c06780dd04de020410981cb0365008e01380eb0ebe124401e80030ec206f41218069004e000c17080eb0ebe008c2488005016e0254348803d03061d840de80150d0603c405c824300b2013c0258045007e15f43b7808100ba19ec13c85bb078a022202cc027016e0254348810b030606f4341875f017205b401482430eaa016448e80c901ca014c03980270d0605b4201841502b6082a039c67904f2009c1c080b7012a1a440c1875f00ee090c039875f09221a0c05c85850d1e06dc08482d911f501ce0868875006a02f40d4802d104a0faa02cc027021605b401487550ebe124405b80950d221a0c05c8243033e1a0413b8281038e0164129841508260c843ae81a700021a3c09680c1019604240398641005a25cc2f0822b0d7605ea034c0a5011e023417c405d8ebe124405c82430192039431e897306a9008e001853b0ec1001601e87ad004e090c0c180eb0ebe1244145811f00060b840c081790ec206f40788015017200a40b680e501c60564002875d05ee0204372824d0ede1f1c13f803f0642035c3aa812d00ba051c29f8153054609241d3877105f613b412584e2800b009c3af84910306000c014816d01ca038c0ac84e103c21d74276885f004600143638103073100f601380030ec206f40ce80eb0ebe03c400a807702da059c08586e30002039407187ad0eba00f4170828f032e094405082e7060e09e4337866d04c60bcc05480b3013a026c031802d0fde01a41cb40a1804e03c40ce807702da059c37180010216000c0de80eb0ebe0054170819704a20b9c1798307016602a4079403d804e1eb4078819d00ee05b40b386e30002) (q (ReplayFast.packedGroup 6 0x20f45458b6916aa1d4c4bb89c5005226c447889a5105206744f7886f00f22754332829f160a090c08580cf0192014c451831f12421e9400a815d004602142ea893f0036009c3af84910052000c3ad856b017205b412181d712e6151c15d875500961cf200dc62d0056012200ac01101922314005849304861d7c0678053016e000c3ad856b0eca05ac41e81b510e60e5c1c6886707360f3c17481d68023009c005831f0ebe000c3ad824f0b7216dc086803280171d9400580e30eb9002e5458761004e06744f789c5005226c400188f1134a20a400d8087003a1a0c00880b7012a1a443ad875f125204342c28835019e1a3c1b0808b0176248453a885910de01e44ea86651176042c0b680b9019201343aa800116aa1d944bb829f0ad62c140e882430046258c04289230baa048408e83e7092200ac56d8037117a002c07b80fb158a27f44fb80210b9605da008c761151629d40ce89ef005226c400188f110de01e44d289d50cca158400f8b55003a1d944bb89c510520a7c3af8b050eb6074440481f115b6018c008875f00061d6c4048adb125206d41378b55003a006c462876514ea25dc4e28029136223c44d2819d13de21bc03c89d50cca0a7c2b58b0503a200044348805072e20ac4b18ac508f620f449180150d3208e40d0401180422b1400a814f07ce008c4b180911246004407b81868047038c3b24021804e05b4025813f0d5216fc449401f96aa007453a8977138a00a44d8800311e226940ce89ef10de01e44ea8665053e1d6c3af8b0503a200843b08765100a007a010cac5002a095c1f3876110d2258c0488923151608e40dc88bd0016202407b401f820e224c3b2401d800600a44d888f1033a27bc00e881f01210076001875b15160ff43af8929003a043456380150ec629d42b58859003e06e402d893b0d4207f44fc8170803f009c001875b0ec21d7c494801d021a1d8c014831d12ee26c447889a5033a27bc437807913aa199414f8ac7002a08140258a750ad62c1403781b5101220ac08a8396803b1d8c01489771362000c47889a5033a27bc437807913aa199414f8ac7002a08143ad80b90b6e00744d7805a803b2c1445e80290b6e2d545638a75000623c44d28977033a27bc0e889c507ce002c3b08a8b003a08e4491881f12c500763b18b0500061d6c05c89af01fd005653a819d13de000c47889a50029006e001875b0172006c05b80950d221a2c3ab401b80061d6c3af8929006500565458761005226c400188f110de01e44e2882913aa0092009c0030eb6090c3af801f01c1000e5828027002629d44e280291362000c40185d9033a27bc26a8077002a036c4c686650c2e1d940b6816702fe1d7c0c081790306006c190801d003202e41218021039216e42db8761151604342b0826901c60a4c0728023062e0c6c02083930c1e1dc4017827303361af402b4021804e01dc0b6801500a21d743b2819d02ce05fc3af804701ca01143b1801314ea271401489b10006200c2ec89ef09aa036c4c686650c2e2b140e8897712c60fbc2fc8829124227b412b88bb00461a0c0c081790306006c190801d00320e9405c8b550da60c5c18d83e7072624ec05881b916d222f4248800b11a20e040108401047e02541da81a30ba20b943104021804e00a400d8765033a01dc0b6801502ce000c063817f0ebe03943b186830642008400c83a50172090c01a80270052006c18d8765033a01dc0b6801502ce05e40c0831707261d740bf80e513de000c40189c51362060c0098a7506420e9405b80cf00b21d8c3af89290aba20f40d3879480b323cc04285d511922a2a01ac269023e09bc2e5803508b604d2023c04500360c8405c8243044202dc04a804680a3038c3b24047804e1d8c10a81f5082a08ca022c31d0035005600a8760805f2da45aa86d3063a02c2011c9c5005226c43ae896307de264c414892110b22a2a00ac27701ca009c0148003100606744f7801314ea1d9412180b900360c8408580eb020e0414434802304d20c743b189c51362176426a8977093226343328617158a1d744b183ef132620a449089ed04ae0a4c3bb804106360c5c00c801d0da62d543af8491023601dc01788f3010a175402f8015003600a418e8763002629d44e289b10006200c2ec819d13de13543b280eb12ee12644c686650c2e2b14434875d12c60fbc4c98829124227b412b8019003a1b4c5aa8181007a0bbc5b440158c1e00540bc80b5013603d401684df0d7a2da401e4015804e006c01480b90642090c0858269063a1d8c0098a75138a26c400188030bb206744f784d50eca08840758977093226343328617158a041c08288690eba258c1f78993105224844f68b55062e0c6c1c9802312760a4c3bb80410c1e1a0c00c801d0da6037445d875f119601dc0ac8893002a2da402381af054e0634582825903422b6c0358067013900f60dc84cf08d604a2017c1b5027209ba011c9c5005226c43ae896307de264c414892110b22a2a00acb050161004e013801b06421d9400180770172090c3b087f701e206f4063831d062e0c6c0b582e10a7601643b184910026042c3718983119609a43e38001032e03941268075043a01040ac830705e6183c16980d1002a043c02281b701b209cc07981ed014e19b401680bd04dd004e01180270eca067403b816d02ce) (ReplayFast.packedGroup 6 0x1d4c545849903fe15c433280910f4a002456289170ec6063c0c8869904c2001c56d400d8cce025c0c58ada800b009c001819d005205b43b08765000206f417080f101fa0bdc0408005051e00fc0f581370ea900260078760800f000c013800b048e1d6c350876502321d7c0418170800300040018027033a05b407e87650ec207140f58029026e1d5401f88928003000c013819d02da002c08c82470eca1d6c3af80fd000e00240068b690022005c0138003033a00a44d8816d001604644bb8499048e23c40ff89ef017e15c43328a8b14ea1584008809110b21d840078ac510f604743b2800701e203bc072875b0ebe1d74494800d16d2002434181fb010e022c07e8183107a004c000828f020211d458280150eaa04f447e80551276000c01381830052002c123875b02da04643af80870116097c46280fd117a15dc04c88b70922043409b8ae30aca1d5456d8071009e18ac31e839706420ec40a6401783d600041478b05020215ac0138003033a00a44d8816d001604644bb8499048e23c40ff89ef017e15c43328a8b14ea158404888590ec2003c562887b023a03943ad875f0eba24a40fd80870116231407e883d08ea00543aa813d028623f402a893b117a15dc04c88b715c6043439b8ada802b000c0ce80290016091c3ad811901ca065441e8ac50d0627bc4d88977093223c40ff85710cca2a2c53a856104be013c5aa80150b3218fc0918003004e00a400582470eb604643af89290d06097c07e863f0c7a161c19080c90cce0ec403f8873079500560138003033a07ec01489b1001604644bb8499048e23c40ff89ef017e231456d80650342031436940138006009c014816d01fa0e5401f81370ea900460718764801b1d8406f876480131d840078762800f1d8400a876116aa003c001800916d229d4545819d0052002c12388f1023226c44f7876505c6024442c8977093207fc2b886650ac21d84562887b000e000c0138683033a07ec4f78029136205b4005811912ee126412388f103fe15c43328a8b14ea158405f876104be03f44fe89f713f61aac36983050072063c02783210b362c1403240078006067401489b10016046412388f113de1d94171809115161d84562887b12760b540018027033a00a44d8800b023225dc24c824711e207fc4f780bf04ae1d943e982df05ba07ec3b080fd0022001c00b8adb002606b400682a90dd600f411a80310da5004e01380030eca03bc3b08011005205b407e80e90d5200fc2f98755046e052c00940178006002c0ce8029136204644bb8499048e23c40ff89ef017e231458281a0802b003c3b1400d80061d843b280110199001e005876505be021c04583310f9a001c01e40098006009c53a8a8b033a00a4005824711e205b408c89b113de1d94171809110b20b7c4bb849903fe15c43328561017e1d8446280fd05e22d54004802d001a003c3b0400d958a21ec239801103d2052c0068b050eaa0aa449d803f1126091411388af002900263b080170006002c12381190eb61d7c2b58761001e000c01386830ec2002c3b28b55118a1f4c0728a7515160674014824711e205b408c89b113de0b8c048885912ee1d7424c81ff0ae219942b0875b01fa2b1443d801900061d943b082f105be0b7400d80030ec2002c3b282f1118a05f4004401b8296004c0d78027000606740b6876501fa04dc0f540198eaa013c006893b031220f434c8b0500062b140ce80291362002c08c89770932091c47881ff13de02fc3ad875f04be23140d08adb0d420a542cd882107a20d2c0648902802f003c3b1401595de0682006c02700061d843b281fb001a23f2009c003028204ec3b0816103dd003e00180270eca00ec402889280171d940018027033a25f43ad800f0ec6002c127400f804e000c014804b01fa05b43aa81370eca000c013819d02da012c09f80fd02ce01f403d86a90ede066424e87608017000c013819d005203f40b6800b01261d8c3b2804b0eaa003c09b807d02cd003e001802701261d8c01d8765005203f40b689130ec1002e3b28003004e002c3b082f105ea1d7c0ce897d0eb60bdc121800f0922010c0e9804f06b6087c1cb400f804e000c12182f7005203f40b682f505e21d7c248804303a60d6c1cb810d07aa240c0a18754801b000c00c806c80171d940e4800b0b7216dc009800d001e03a2009c76100260e7c14340138006009c0ce802912fa00443ad80fd02da1dbc17382df02961d54027821f050d0046001833f02fa0022005c0270ec2002c0d6801100f6224a005c00b0ec61d840e488cd03dd00460138003033a1d840d6802901fa05b40b38893007e04dc3aa400b804e000c3b0816d009600ec09f876501e21e22002c76505c20d92001c76501d61d84072800b0eca0b84009808101e20a3c371801b00061d6c3af856b04860044462800b09261d940b5801509220b8400b81bd074a0d34272886706a611dc016824d010203c40f481e5051e1b8c13a800480371d7c001875b002223140058493002a07c403180291012055456d856b04861d940b5883d09220a2c5458b5512ee26c447889a5033a27bc437807913aa199414f8b0503a2008c010809102662b141f381ab012d004e00a8011118a002c249876502d6000c3ad88df002500560138011118a002c24980030eb61d7c2b5876502d6))) (q (ReplayFast.packedGroup 2 0x2dfc05786d311fe1b640fb8083046221c4076802d071a09e413785ba800f1d7c4d889ef11e225dc008856b107a00243b1849903fe02fc5628753151615c433280910f4a245c12b8b6916aa0f9c09488bd001a000c0058765000203940ce81190052091c3ad876102d61d7c4d889ef11e225dc008856b107a) (q (ReplayFast.packedGroup 1 0x67429d8029048e1d6c08c876501ca05ac0028195000e000c013800b02321d7c0008761048e1d940de84910eb615ac12180090ec607ec043808b16fa) (ReplayFast.packedGroup 0 0x160a000c000800b0ec2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008006000008000002000000000000020048000000820080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008006000008000002000000000000020048000000820080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008006000008000002000000000000020048000000820080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 59, 87, 90, 101, 157, 183, 205, 206, 219, 228, 231, 234] 0x49008006000008000002000000000000020048000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
