import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e61ec39833) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb6565234)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x139842)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13b66f4dc)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12f82e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6d8623e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13065927a)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be33c4f88f)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1358ba)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1448d8)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1dc39857) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12d82a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbf57723a)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13b8c6)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4788b) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x10de14266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdc5b1360)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1322240c809)) (.fork (leaf 0x2022043c871) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x102dfe3fa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x136e6627e)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8c5)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14a864))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf25dd256)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba56d236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13e675282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xffdf83ee)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xca58d240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c5b8a7)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x109151) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x128820)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x149e8c516)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x1021e43a869) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfadee25c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc357f23c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12be50278)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x20238440861)) (.fork (leaf 0x14224447889) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x110619430)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144e82502)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xde13c1780f)) (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x105e04262)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd1d9c336)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x140850)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb255d2b8)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11c63126e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1478de)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf05d9256)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb8569236)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12263d272)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15a29416825)) (.fork (leaf 0x15626c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x124898)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1418d2)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x79072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x101147) (leaf 0xfedf63ea)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc8589310)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13e8cc)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c4f89b)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11462126a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe3dc024e)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x148e8a512)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf85e925a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc157b2f4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x129e4c276)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda1ac2684b)) (.fork (leaf 0x11018f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x134838)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdd5b3364)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0xba1340e80d)) (.fork (leaf 0x14622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x103e003fe)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x122894)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea19422825) (leaf 0x137e6827e)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1298a2)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14fe9828c)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d439865) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf45e1258)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbd5732e4)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x125e44274)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xee1cc1b833)) (.fork (leaf 0x10f18d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ce12266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdb5af24a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3785f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x101dfc260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121812)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x116e2626c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe65c5388)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14c691520)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5702e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xfbdf03de)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc4d82302)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12de54278)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e440879)) (.fork (leaf 0x1a224446889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13e25c0f817)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x107607262)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x123896)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb4561234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e635270)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1546a128e)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc31833) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12b826)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11b806)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12163b272)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x13623c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10614b) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd65a5348)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xfe5f525e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc758730c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13165b27a)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc4f897)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe214427849) (leaf 0x113e2026a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x148689510)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x110a1f)) (.fork (leaf 0xee1cc2b837) (leaf 0x160eba296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf75e725a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc05792f0)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x128e4a276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbe15c27847)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10e615266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14267d4f8)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19222424809)) (.fork (leaf 0x20220438861) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xcf597242)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13766727e)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13783e)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12c8a8)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x125643274)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622b41882d)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1338b6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12581a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13f677282)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x130830)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcb58f240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13466127c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac568ab)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xe5dc4250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10a16f) (leaf 0x14be9028a)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x1021e434859) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef3dc)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc3d802fe)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12ce52278)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xf61cc35863)) (.fork (leaf 0x1a224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x110e1a432)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x145683504)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x106605262)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd2d9e33a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb355f2bc)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1388c0)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12a824)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x15369f28e)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf15db256)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb956b236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2444688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd85a9248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13de74282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc3583b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x109147) (leaf 0xff5f73ec)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f27c)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da394568a5)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x114e2226a)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c124e)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14968b514)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x106a0b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf95eb25a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11e88c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13c848)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x11718f) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10fe18268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144681286)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1318b2)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd159b244)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13866927e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb155b2b4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b62f26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe9dcc252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x150e9a28c)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf21dc39857) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf55e3258)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11d80a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x126e46274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x19e2444788b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d613266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14167b4f4)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18620c21803)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcd593242)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13f84e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5b036)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x10c145) (leaf 0xfcdf225c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11f88e)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f65727a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023fc4087f)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12789e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x146685508)) (leaf 0x1181ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x132834)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd4da2246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e4da)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb5563234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11f637270)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xeddd4254)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1488e0)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 42 7 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61cc31853) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1398c2)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf616c1d81b)) (.fork (leaf 0x15623445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13be70280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc758723e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x130e5a27a)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3545a895)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11361f26a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x148689288)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0xfe1dc39837) (leaf 0x14b866))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12d8aa)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbfd782ee)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x128649276)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xda19426845)) (.fork (leaf 0x19e27c4780f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10de14426)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdcdb224a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x14267d284)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15222414809)) (.fork (leaf 0x2022043c861) (leaf 0x150870))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xced96242)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de39c678c7)) (leaf 0x114197)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12c828)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde1ac1782b)) (.fork (leaf 0x19a2b44888d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x133836)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13ee76282)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x102a03) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1005f93f0)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcad8e240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x133e604be)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17a2ec568ab)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x115623444)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1288a0)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x14585a)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x1021e43a859) (leaf 0x14c868))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfb5ef25c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc357f2fc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12c651278)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1cc32863)) (.fork (leaf 0x16224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x145683286)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x420740c815)) (.fork (leaf 0x13224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x105e04406)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd259d338)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb2d5e2ba)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x138840)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xeb5cf252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf0dda256)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb8d6a236)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13d673282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2102202402803004)) (.fork (leaf 0xf61cc3585b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x105147) (leaf 0xff5f725e)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x132e5e27c)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d4568a5)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114621440)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe3dc037e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14968b288)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf8dea25a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11e80c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a64d276)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x11318f) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1348b8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x12689c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1438d6)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xda1341680d)) (.fork (leaf 0x18622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x131832)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd0d9a244)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x137e684ce)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb0d5a2b2)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11ae2e26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe95cb252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x15069928c)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ea1d439865) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf4de2258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbdd742e6)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x126645274)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf61cc1d833)) (.fork (leaf 0x11518d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ce12422)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdbdb024a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x14167b284)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x121892)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5b8b3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11762726c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe6dc6250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5a034)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102145) (leaf 0xfc5f13e0)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11f80e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d8ca)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12781e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x146685286)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xee15c1b817)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10760740c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd45a1246)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13ae6e280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb4d62234)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11ee36270)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xed5d3254)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x148860)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12b8a6)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb7d68236)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x121e3c272)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xda19416825)) (.fork (leaf 0x15623c45883) (leaf 0x154878))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x124818)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x141852)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x73066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xfedf625e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc7d8830e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13e84c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec4f89b)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x113e2043e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe35bf37c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf7de825a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc0d7a2f2)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12964b276)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xa213c2684b)) (.fork (leaf 0x10d18f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10e615428)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x142e7e284)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x103e00260)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x122814)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1376674cc)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1378be)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x129822)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21d439865) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf3de0258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbcd722e2)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x125643484)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x185703604))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10c611266)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x142854)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1308b0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1346614c0)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe65c5250)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14c69128a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4f01e)) (.fork (leaf 0x1021e42c839) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc4581300)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d653278)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023c440871)) (.fork (leaf 0x14224446889) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11161b268)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x145e84286)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbe15c0f817)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x106e06262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x123816)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x11a804)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11de34270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12a8a4)) (leaf 0x1161bd)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x153ea028e)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf1ddc256)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb9d6c236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x13a844)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x19a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd8daa248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13de744e6)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2402803004003004)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10c147) (leaf 0xffdf825e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13365f4bc)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3945a8a5)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x114e22442)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe45c1380)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x149e8c288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x1021e43b869) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12e8ac)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc2d7e23c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13c8c8)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x12223c46889) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x144e82286)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd1d9c244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1386694d0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb1d5c2b6)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11be3026e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea5cd252)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x14785e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xf21dc39837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf5de4258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11d88a)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13b846)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x19e27c4888f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x10d613424)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdc5b124a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x141e7c284)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12222408809)) (.fork (leaf 0x2022043e879) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcdd94242)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13666527e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da394668c5)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x117e2826c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x5d03a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf23e2)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc658523e)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12fe5827a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3345688d)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144858)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13b66f280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb5d64234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11fe38270)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1566a5290)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 36 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc63b788e30ee5083e631820f18c90fb644b81e0874720fc0ff83a287d330cc61a87890f1607421f3c1d10c3e1b821f2cb95174d0f865fd820917f90f7664183dc87bf16dc41e43ab875632321eec3ab19150f6e3bd877910a90f66405880510a90f3e3b88846878f16ec2db43c39016180c41543ab990e084464443a98b0e16140e243a78a8a211a1d1c83f033a077a0bec17d10710e8639a870a872b1a3c3488854871f18ec42341e383c620fa0b6c16d1085077e0ef883e87031b240e241e983d220fa1bdc40d10910de61348263035d0dde265884281cf09cc07343758fe21f720d4c1a7033a06940d4883d035e205c2d680010a8a07121b9c1dd0a5e154c295437183d2226c0f1417782ee20e21b7c0090f96202c41543658d06238c343434f8d261a340e843498dda0d221a6c71b0e2a2152170c2e105c606ba0b6c16d0dba0d2637881d081cf09b40d740e581ca039c0e44347907a109403f81b8868b109420443418c461df43aa433f8d621ad40e2433d85ba0b6c0d7416d90861b640b686dc84af1abc12b433b85760b040e44331995232e2114c22916190c561148b0a861708a458442e784522c1a172c229160903ee07d8a1e85bf03ec50e42d781f6286a168c0fb14310b3e07d8a16843f087c50842c5843e283a15bc21f14190ad610f8a0a8563087c5044221844227ca157c22113e10aa611089ee854308844f6429f844227aa145c25113210a26128898e850f09444c6428584a2262a141c0f912dd08c6118895e84bf08c44ae423d847a2542129c23d129d088e4a08253044624ca12ec253125d096e4178494848f20c41234239905a08e2034c82d00d101264188048846f08dc314884484b318e43b642578e5e1c1a12ac2d7035d01d603a81ae8497076c26286bb097d08ae58f863b164108a65808001160505ce0b98838844b1f1c3ba408589be021441e422193ce07744f4421f940a281c08dc839023620f42a38846843b27d444489f684372884511814f107103ee50981fd1429033e4dd80ce8017002c4e689bb0436002c1138251139a03ec4c089911346002c4e789ab1369086e4ca8881132d03ee4dd897710f225e2005c25501f609444c98227130a092c4ba823112ca087c10e8221044a08a410d800b196e32d447a400b8016240a10dc21b122108a6114891a844b08944944221844224e210ec21d1291087e115895681f7094411380f9046208f44d389a9132e26444c0898312f225c44af895104ae088c10f8931126624b449080fb123d095e4a0893d0a0509564d589b884a7094c48e81d5123d094e10f892084a3261c0f88988844f03e4125897281f3094412982270446087c4a18945127a24c4499892d124203e448f4253847a254a128c23112c1092e125823d04562552125c23112c508f64a58003129908c64ac81db12b508ae10e8227128d0876110821d126d08861128221124d08961148225123108a6114822b196a32cc479422b80162402114c21b121d089e10e822312690876110821d124908861128221122d08961128227196632c44784227801623fa112c21b1219088e10e821f12450876110821d122908861108223196232bc4774223801623f2110c21b1215087e10e8913043e08846568cab11d5088600588f8843f086c483421d843a087c6578cad11d9087e00588fa843b242410dc8311209002e41688f68013002445e800a8433002445d800a8423002445c800a841f002445b800a84130024458800a800f0024450800a800b0014432800683fb0014431800683e3001443080068007001442f80068003000442e800283bb000442d800283b7000442c800283ab000442b800283a320cc4178850839320c4416884e838b20bc419884c835f20b4418884a835b1d1400541ab8e86002a0c5c649000d05fe323800682df1914003416d8c86001a0b3c641000d052631f8006827f183c005412f8c1a002a096c54d000d04ae2a58006825314a400141278a4a000a092c4eb000d048e27480068243139c003411f89ca001a08ec4bd0005045625d8006822712e40034111896e001a084c4b5000d040e25880068203122400140ff890e000a07ec483000503ee240800281f311fc00140f7800e11f400240eb800e11ec00240e9800e11e400240e1800e11dc00240df800e11d400240dd800e11cc00240db800611c400040d9800611b400040d7800611ac00040d5800611a400040d38006119c00040d18012119400540cd88b60022060c457001102ee21b8008816710d400440b188660022057c3dd001102761ed800881370d240044099868e002204bc25f0009025612d80048127095c002409184aa0012047c2530009023611580008117089c000408984420002043c21d0011020e10d800880fb049c002407b824a001203bc103000101d6080800080df03fc000406d81fa0002033c0fb0001018604c800480bb025c002405b812a001202cc0930009015e048800480ab023c0024053811a0012028c08b0009013e0448004809b021c002404780c20002020c05d0009009e02d8004804b0164002402380a60012010c0270001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x83e1078c61085a315a107c20f18d5120e2418c5f085a3152241c20f18d111ce2398c5d085a314a239c20f18cd11c6238848917f111c61f08c04862b0c542448bf6862b0f84601430b861612245f9430b87c22ffa173c2e7061608ac595430b891a2ce2173cb3b16890b5e16b82e704562ca2173c48d166d0b5e59d8b4285a30b4416b822b164d0b5e2468b3485a32cec5a042b7856e0b441158b2485a3123459942b796762cfa114c229056e12b457842b7800e2bfa15ac315056a12b457742b5800e2bf2150c30b054212b457642a1800e2bea142c2e7050a12b45754285800e2be212fc25f05ae028c4fe82b684bf086c514425d84ba0b4415a82a113f5097610d8a2684a70a14241848504be094c12e849288d714ec41d428f97ca2f8c38e8842818b16e42de85bf0b7611c431781d1093e1a0c23584728187210441a8037018a030c147887308c912fe00086330c2511ee0ed84c3097d0f0e000847a801300241e14225908e091411242138406084a125c4fb0af2092a209c059009a0bb2027c04f00ba0bb21f9c70911921c420f2c83f07e622440f2440d9092104c44d840c882310444244409881221222acc413109115562da883c8aa716c441e45518b2220ea2a7c58f107515362d9883c8a9716bc41e45498002184a2a3c755108914fe3ba88468423084441044558eda211a10cc21908a9031e06388348a7b178c41f45358bbe20fa298c6db10850dbe399836e845b0004116452f84121d1a295c663108114a63308840820b0774082452783fa153a031c1db00c5032e06588348a4b030c41a4523818a20d2064c0c910690a46148884080530754014417982f220e2286c28f108109860028260826307f4098417582ea20e202fc00300bd142e0ee852a837b06f441e41bf837e20f20ddc1bb107907060e0883c85330a644204297852e2102149c293108114263ab884489db1d6442244eb8eb62112274c65b1081139e10c882689cb197c42044e38fc62122270c0091055137e3ed884889a3179441f44cf8b1a20ea265c7511089131e3f2884889831f8442444b98fba2122205c40b1091079e0f3883e86e30dc441f445d83b612fa154c5e1107d0a1e2ee883e847b002422e40a38552028c4ed89dd13a627444d5883501da26ec4e089af047a09f64ca84f9132d028e14389bb097220d44d589af047a2654051899684ef09dc13e81ae82fb20e408b818102f912f601381c88927124c49f4287850e271220dc41b18f912ee20d8c7a89730a1c4e34485890a25aa241c48312f512de41e8081041606e225ac65d108112ce62c87c918b50b0e5b882c316e512c655485c1155512be5df86f31781024e420829101260a4a256cae704062b92255cab715722aa45558a9d113a2a52254cb710d2a2dca253c5ad10790a5614a8840894b13dc2ee449d8f9a211a24cc841053221a414a4479869e11e40e84497816e113c0f5417b82f620e224ac7eb0fd22152245c3cb02720e92144c5530ab60712101c605107e080c41e8608850720fc0f783f283c320fc0f781e104a3069c0d281ae844f137428742218aba157c0e2421f83aa122a10ec8410f46198a07dc83b0b2a233c2c8407780ee02340d740f9907a150c2dd85b0819f1aec35b81c481731c2c47287068017087424a80fb043e08c4501822105120a0c00580f9044e09444f189d113ca26544d580cf132a27444b380b91069033e4b78983019e265c4e9897909fd033e4c8897f131e26944da80cf13910a0e141899f135626ca144c9ab051226d44e5800b13c9125610d8a2c843b28fc51e8495043a28ba24ac23113fe0b1416f82af843628aa118c2af092a0a1c4e58231051226da24ac9e1050e27144dd89df13a622144e84287846226ac4d9423d8446266a118c22305062682111c287092a125c118823d0926088a24bc48512d91256241897c892724ec251893c800f2bcc0038af4891b2cb40028b2e89132fbc39e8bf0885b1224216884518a21ecc62744899082313c1e08c50885b313c1de8c50883710b463c841b18ed10b62168848890f326410c8c9a851732840048ca285130a0c4d2828b0906089c4c042838512121c2428282890f120c4bf448592ce20ec1bb89688437288410d883f0ac2288a115c22b108d06e60dc883c890725dc042897889032dac5bf8b8116e22dcc5b288ad16b911fe0e8847d83e2072223dc24304ee08b223cc61f0cc511de391872110a911d62de85bb069d11be000826b08dd11ce350885488e319fc344849f08d6074434c885488d71a5c235446f846608b2236c59310750df6619837d186911ae34e81d085970b2c34a884088d321143ab88e10eb1119e36b884288cb0b3416381c8838f20f40e081b900f207240e581c710a5117e42487db11ce1f8a12ac2d304a9070e0e1883c8837106c22f8844881f103c4244463909220343ed409185d20244177446182860ec40ac445f900220ea22dc5ef106a00dc0624459814a02a40d7445786ae0d540d7444390861b7447086de823f144c08f850e88771b6442144398ea6211221bcc330f0230d21dec3bd0f5a210221ac83f040a10ce09a837088631c9c399885487031b2c1c0442f98fe10ac640442d98ee31e43f988428853222c0bc442794b629c2201c7350e250ffe26985b287ef1b8442143f383c220fa1c1c38310a5)) (q (ReplayFast.packedGroup 6 0x1b5e5c885bf974a2edc2df407180e2019233dc83f03fe19ea365cc2d0b6619ac364cc3d1846309a30ac6150a91063e52a818f14ad15460b5863488eb2e7c5d98bc687ff20ec2a788cb0aa10cc641e834f08ea0ffa111c9ab0445094e198803904a51b1e09a86ac8d8729540c48a5686072efc1818bc08d5b07242e786ab806218d2354c2af05bd1a9e53f8a868c7718ec179412387ee048c21d46a38c2e15220cdc27b04ea06ba0ccc199033606ba34fc49f0d051a7641f81ef026a078a34ccb0f046e2c4234bcaa90b8a2aaa33ac73d06ca127a2dfc5a50aca169c5ed85a9062a19d22dcc5b90b7d04be097846c899714dc3bf84ca8c8720f42dd8642843b2104312821c8d0f12841b240f186ee1492077c9d313a203bc07881c88b7f16fc42a467d976e2f2a032c06500c519ee0a681de8cef010c2f146758b5a30343358671983619be6158c3a8cdb18e43e386888cd715fc24483ab0b020abc1ee82de886b10d441f451182120454288443583de10d2334c5bd03a1139613d827504a112d625a88dd09c9199e262845c8ccb1324371412b887204ac275448f891e087a331c8410f460f9e312811389d2044c295416d908605b41a484c907cd198642287a30c95197e1d7848a83db20fc0f681f906e1197640188428cb3193432884ea8243133c090846c8cab1a8c34f88548c972114266861c8c13182441e40ab8812109441e405b814e02ac0d7405780b6015c06446498f821e6c3cb464790820ec401b8290837b06f444581be8c8b068c0d085b48c87150c2aa4641833a180231fc7c10c7b1e743cb463582b2221c0af46318126173c0ac40f381ea03cc42945fb866a028418f43db8bf6180c1ed43f1823e144c08a84cc87870fc44234245845a0f0c122867e8923124410f462d8526228c14b4629908613143ff8563908618942b1449d893a0f2c31343c7907a150c1e3462783a20d3c31786888c3b211427584ed0c42184e29b81d082df13b40b784388c231c5c38f83da8c1f14dc2a7460d907a1824423460b8bd6155c2f3447988f22102304c4d30b7a0f7e1ef88d10a99181630b84be8c0302b42e444df884a10ac26f44cd8efa1dfc0e8447b899a11ea214c20303fe14f20e1c83d038221ec0e14177907210a40bb45f38aae1e943cc415184de02ac0a845f18c3612fa2f2c08509b20bb22f1c02b015604dc014406d821a0572033c06d00ce10222f0c5350bce06742ff883c8bbf212421284090bbb068c0d081ae8bb7080c0ff82868bb317ec2f4853c8baf04d409d82868bab07bc0fb853c8ba708cc0d7810b06a606842e8c119020905560aa888d02ad173e0c08185039102de05b8335063d17260ff81ef026a07aa2e1c035030a056a083c107039105460168151005116de277845c8b6b09fc14081ae8ad718c42a445698e3a210a2b3c71d0e32210441a83b1006e0a4a11bc2370c4e21022b2cbcd17662e5c5cf456390861c6421d4561982a3092185cc0917ce0c2a2adcbc317a90ade15b8bb48a772e6c5da44c397362eba256cb771719126e5a68b60891b2d345b342e585ca1232249caaf1589121e5578aca890b0b1c54c447f95062a62229ca83153d086e10d8a70885b28cc526441b9466291a1a1c2cf0ad62f12167c2b70ad22ec215bc2b70ace2e7215bc2850aca2e3a142c22b0ac62de2115c007095a2d8a003c22b050a0adc0038b16845708ac5a74285859e0a142b08adc859f0b342ad8ac6859b0b3429d8ab0859b0b1c2618a9a858f0b1c2498a84858f086c2438a728563000431986890c96184a10dc21b059e297210dc21b0562292210dc29f043628d212ec2cd0d361a94163847e842f1cfc24d4215842e0852025c217009509361a1824c8477114c11d406b88a601aa111c2231382097424289d8853f088c14f842d1385083e107841a8b0b083c2c2457f8afe16122d9cc31188116c66178c408b5f30c461f45ad985e30fa2d5cc0f184116a66078c1e8b4f2f7c23845a5977a2f422d1cbbb17a116865de8bce8b3f2eec5e7459d972a2ea22cdcb6d170516665b78b828b2f2dbc5c2459585ce2d62114cad10451164e56982288b232a9c55d458f954a2aea2c6caa71579162e53d8a908017002c53445898016299a111c589044626722c4c99913610a2e648828a85bf323c14542c599223252157cc8f1929028e0518a5084bf028c527400b8146002c529423184be28da051c589055e0b7c16280a3046228022c4c25f1475161e12f8a388517324c14543ab990a0eaa20dcc7508351616639841a897731c425d458198de12ea107cc4d041d15fe625820e890731242414489988e120a239cc4508e511c65f68470862b2fac18a43e197d20f842448bf487c30f84600456b975a15a65cc8567971615965ba856396be12b61158b4a85cf2c7417342d796360b5a168cb1905a1123658a82b68457001c256848d162608ac591448d891a2cc2256cb3b167908a65718228856b2b8415a42a195be0a82172cadb0509001e2b082e5000e2b642568ae8800f001c57b45619586156e556853b952e130e540849394de121e52c82cf948a0ac610d8a30853f275c12e421b890a086c16782b113f2275414f421b84362892242c9bf085b26644d64253925a094a198c92b04a50a2e198828b090e327a145c28b194d0cc6198842d090e3272216c28b1949) (ReplayFast.packedGroup 6 0x133e2b487190c8d0e8e0fb84ce829f20fc0a783a2900f1c641f9478386521e0a401c5730dcd2006040833505d11fe656b81f715a9028e0518a4314951fd65c48b870d7a210a28ec7c7108d146e42285390c4a10e2094c51b0a3a074208ec11d02520712190c31f064a0c8442947f390820eb4119829089db21142a388df09d915f62be883a89e713bc27981c48fd7061c0c188528fd30ea43f347e38f2e23543c847e188a205340f547df945e10b452f8a610d86290420d47dd907e02b40f783ed907e0fb40f144e1902a13823edc617019e15223eccbc7179212bc5d584c28e931b043cf45ab986e120a2d4cb7b05861d4a2c8c5ff050d16362c8858d15522aac5508a95113a2a4a1f8c7190d721c4a009c01100260954121833305d109f64dd827d04450f6e1ed83f088e311c42d542d188e216a2150c2a105a1097e12f8a628147028c53245ab8e9216aa3ebc74918390b9e1f08bc317b10b5e16b869905ce2d6a3eac2d716ad1d2e16b8b5487c30f843a5431597ba0c520fbc1f7106917862be85570bd617823ddc0df0f751dd6359877484b309644234675866619d2320c44f0c8102ae2bd88490afa15b405545d98bb220fa2dbc579098a16da3e9c8490fda1f72302c6b70c090d061a0884486e7036c1b944658d36119435286ca83cf079c41f4435815210d225ac4b5108118b631688408be31adc2f84239846e08e2034c37700d110b62c3842c8fa3080c2ff83708e131c2441e47cf8c4a1e8c27447cd8fe213023e4c57b09711f0e40688468f832f6c18a47bb8f762112021c04300511ef61df82188dc7212435987f10ae61b8a3ddc4cd0a6e151a3dcc5330a1518de35886370f3d1dd63f885730ee91ede1b981c48f6b0d441a981ae866f0cdc18f437381b203542b783728b4f169c2d442cb96922d42164c2c90596214a2f9c7c70be51ece5e387af8e962f5c1f041bd837a20f23d6c01d003603bc41a47a98e6a1c1a273c7f909cd0b2e5b882cb16e51e7e30d854885932dcc5b882c9095221022adcb71115a2dca208c55b0615102e424840b115e10423cec55d0f211e6e36f87968f13057c435815c8cbb197441d42598f8e0962063c0c71069025604a81c88f0f20f454984b1153a2aca076c835135603b2338c4890e9219c20a9c153001a09cc016838289572ae42558a931539079e0f3887f03bd0e0e0d7845900510df66198c3506fa0e0a3c2caa90b8a2aaa0cbc1ef02b106560ca819710a51e0e19388528f031d2460d47798bda1ebc273477789fa13ec0e2477590221f9a3b9c2ef114a0bb231dc6370c751dc62ff84a68edb1db442242118df208423b7c57b0fe21f9a3b6c547119a13aa3b5c583101e1f9a3b4c6fb099a000c17e81c88ecb00dc0ab475b8c6e15223acc7ef0fcd05ee41c817910da05ea090c46b02411d5e10185548eab20343f345ef821e056a235c5eb0bde0562087c10f08d621123a9cb5d16f62df42548b49093515d64208037076e0a420bfc52b022605fc0e8419f8aea067c41e40558a4a01542914751907e114405686d88e9f21240ce834480f7055c03d81588a2f144c4628516812f025c0e4429f8282055a076c223053e03b44dd44918942124236bc73509ee1c1a365c1fd03a112ce25986ca851f12cc1478c0717022e4c5bd86d684631bcc5218839145e1b0c1188a4b14bd16fe259828f180e16fa335c4b30cd5169e14785a68617301c147830a88e712cc23943e1851e0f822c3c6f30b0d0b9634c82e4800f1bcc34c8253000e2d9a168c69905a10b5e34c82d68b2b1a642ca425f8de6097a3a6c6f30461028e37980a284571bcc34c825304551216379825309090b3e12986990de60b3a142c2530de61a641428b8c859b094c37982cd1589086e379825304350a7e3798253053d088e379825304450b1e3798253058e2a7a2c5c00b0b150ade379869904a60ada2bfc4b30afd083e259820e8b0b12cc2c244838966120a244c4b3091116ae60385aa8b53301c2d44315851e0c52238c28f17c211c23a5cc0718151d266038c0c846f08dc4214147828e052c0d74747907e079c44181e88e8b12ac53e8a868b8b171c2e281d08e87211c0e884cd0c5e0f3a064c1ef0286055a063c0c910ce031a3a0c6330d451b0635f86c103890bfe5b8825d16e50bde17b82ff10a50dde1bb883a8e7f09ac13881ae8dfb1bf40e2473b907e0534399c1ff03cd1cae12986f31486086a393c2bd057e214a392c72f0e251c8e2b9857b107a067c0ff81e88e4312cc61686c90b66161424486ef875616041ee86ee8e13152c46b84a68e0708843c845758aea20ea22fc44f08bd1bfe3d187968dfb21143f685898c3610e2005c6f30b12002c3618a408017097c00546f393ea1bcc4fa810f13ed1bce422846b13ed12ce259884684a7094c41a46998d32210a377cc97051513c627884d708b91bb641f809f040a1a7221ac1410a2901b60c0806c88270cac18f40cb907e027c21a404f8826013c06546eb810a137417646e7901e1f9a076c9d301da2742310c4f109ea07121b9c1c50a8a0dca28ac02b0051040e28a81030a1d1876422884103a21874310818b0a551b8e424881109811b86199873d069e19d4313460f907616ec30746df8f660ef442246dd805e00a236dc633038901ce0398064882b107420b84148db320fc0f7814303c5))) (q (q (ReplayFast.packedGroup 6 0x1bec36541b388fe213a0d8c1b103660ba2109c3d90fcd0336312882e8107033428e8082815f2d941474083815e020c1e88213042a0f5a377c78118da1bba3fbcac90541025e1798053012d1f6612182e88f732edc2d285650b4e1f042d687810ddf30ac059cc3b09121bba04cc2a305e602cc04c4297852e210214cc2430459026604c88528167107405982f2852f0a6443582968cdf16b43c0866f0cd51dbe1c2838703911cee3e386fe8a832e845d98b970fb1089611285410e1f13dc39a84d88cc31fac315c1f302b118362a287b88a8320d411286d707320a12296c60d1089142e29685410a1517460d085d08c1b1ffc33045818fe2200a28ac2d5064602b418f44d98e321c4a257c7fd0fee215224ecc2b0b6616021e3c1c5073713642db4305908a18943d187ff08710916406876e844b12bc423883507260e241cc839b072e147441f862b03de20e41e283c90e7620f42678735112e07b434e82830fa220ec0b8819f034a183428a849d04a20cf406f83c7045a09141128503108a0c143874897815a13e43874225908e13341124885910a2112448c49b0959223e30b875a893b1cd424e47c9815a13e43d4473b907e067439d40b785aa0c8c05b449d8796127424f83650d4a0d3c24c449d83a2127431784990de71a6c342430585aa21bc190830506561bcc42946e790820c8c148462b907e12bc42386e7108e20d41cb883b0fe2200c41e873b107112be25782cf107512be424883b0fe212bc0cf84b8895f20d41cb8847107621243f884c1107a1cec41c42cf90921fc43e441cf9552073c555425384a60b3c5d584af082116066118c190ac2309c2c046158c5618522fdc2d5064617ea2c0cc3d0b011a06317869b0d010d1616a8344911718942334889907e155c29a48878406079a428c8d110a11c3e39a870e84b3096442348858cc619822b5c61b0ad521e630d856a8b5716b43c085aa90b70c0c0e482fd977e0bf45e047558d661d52428c0e101d615ca2d5cc2b182e30ec61385ab0ddd188e422862310a1207630d86330a9105260a48684902b1a9433a4573908e133429f83c30c5e150c0e84259902e0962260c573101e1302373c19f033a20ec41e87f10dcd1fe643c81d088ab211c22a81c48feb0d3c40e47c38b76153a379c41904311a1634288c10d111aa634d81d08d332e5c1294225871e211c1e788d10449160624185850b020eac1ee86a88ac3211c6118c270ac110be2c083dc87c3105c20c885286871f0c3f340ed902a03b20efc42f03bd0c2e3fa885b102a0f82129c7f5102a216c3fc830b0d32094c379834317a91c862178720851f1fd4217828e8e57216c40a872a8b7f10bc2df466b885e19aa256c7f50959001e42d88150ff2001a2cec7f50b390f963fa83e4890b205442d8484859f1fd442d88150ff20b3a166c81510b60b3210dc81510b6086a111c8150445109e42d8426858f216c40a82c68017216c0058a7915210ade3fa885b102a1fe415b43ab885e0eaa1eec42f07b9220e3fa8b909103216c53b487f90b629d243ec7f5172521ee110879890f318bc31388c10d0921de110853488ab151422a48758e7221ce250867e90df212420b841d0ab119a62dd8668805f00bc014428590820c8c323422b90b61fd440a822b095a170414246ef885e1614377486d821e151a434c237093121963d285570f25218e41081588ecb1e8c42088210f4a1d922f2c7350e1511762f2845c890f11fc24382a090271cd44094861806e042a305c8490fde1f22085c10b02af0eec0ab41c38f461e4a03ec07d03850ce62ff856d0c15009e02e8027012908f619c823c90bf21041dd850c8b83156c5ae442f885e211c63f881b190110be217883c8b17216c53b858a89572a8c25541cf8b82073c41e485d827620e22e8c10b0ba1216e535819f14d91d1641e8a9515421d1242cc84905aa1094416c849105a1022012c0250391215e3c08c2a90a321143be84ea909f124c172452185e221ec17941cd9552073455542018af620fc056813503de1c8a0a1c201028607bc04f844d03d5147e4e989d10a42147c42a484d81da20564ca84f9132d15f65448a9d1029067e0cf857d107d212e38c80cf07e51a2e39a868a906f1d2c5b44833835e20c603f82e8905f21143d184ea905b22cc207482b8aee15e40e248299086119c47285308def210c38c83f68a171574285429f80560a7a365c2fd0dee1b2a413c039006e14a2412cb7f09022dc45b9881916a21a6c3c2882385422acc564446596e211945b942b385660ab414a45a988fe124c172848d0b510f863fc83e10de61a64129834317b10a863fc82a085cb1fe417242b58ff20ad22c9c7f90b2508a63fc822884571fe411542858ff20a12365c6cb0391208636f83c1108108fe11f822c903f1f1c3cb44b385de0bb439e838f0d11077e61188470fae30ac25985b3182e19ac6098437187502d641f81ff03bd00a605a803f00510dee41f844d0e7505be19e837a825b05bc09681d080a70bcc02982e8903b0d9424f862686eb212435c83748eaf1cd427b87190e151a9e55b84ab09621a9a1d3c425074e20f21f6c1e307da1d5a2e2c5c510751cee41f873b10fe19ea34bc697107520665b886a516e5205655a8a7d08fd0ece1d986df1081204e38c87108ac330dc61c8437182615823aac7ed0ea9) (ReplayFast.packedGroup 6 0xe3c12a446b889e14521eec79f044104f60f7813d10c10a7614e8ab285e720e452186c30455010602082f287ab1cfc36e43b990820eec0f788a910c21cfa192c9d313a2227c077430d841e11cc1d584bb058a0f741454095907e07bc28e87c90f2e1e44410885d012a056204cc32b10a501be037870f01310a6e1dc841905350a8610281ea85370c940fa821881db15b40764201806e0eec191873f053503b62798590813320d441f81ef013202b441d80ed033e0a8441f844f1092080441c42a183ca20e2076ca2f0e9a028c2c5888114fa2a2c2c68ac1045203b43ef887f150e12ac56682b505ae20d441f81ef013202b4037884710762eac28e8c4307aa20e409a81e50d3a05c43ee8203084e20f454987870c1211fc258830d1592124c15082e50faa2d4c2408b6b10fa165c2ce81e316ba12a45b2846b11062e945db85a50aca13040e98031006e2d1c24d84ad0a820c5423885810f3631b403681df10b60b9c5cb84c289831bfc42241e389ca145438c85e30b52050642287ff1109020e41f81ef028200ac31a808303c511f630f868d0a5111ae2548b7a88bb1a8c110445b872a1a0a1ecc6090c8607421eac44f09721fc442443d38f461894299875c861f231407c430d90921fc426042ab9036203c15141d3826a074c2a842a390920b54416429d89622a5213ec7a30f2909366198c3507d20e1c1c2847c83f7225c0d8c63502621ffc422417d800a04a2098c63502be043c21c409d907e079c1b880a904a10266037871907e501be41d8847108209f441e809d00de15ec26f87f10fce20144058835049a0b3c16a8099026200dc45483230a1a14743c8883902fa190427b87350a7a1764389871b0caa1a1434186330a0e16dc110417d90ba0c8c01b851d03ee17a42f685cb08d601ec32a817d0e7a0c3c344845b01e20e3c319802708ba08820bec685071e01042904131908e208440f409990820c8c16a80370a3a0ccc132829d0aea0a5c41083bb077e20cc15182bb055621742ae855f05d2014c41c80850676173c1e685b702fa045c37e81fb0362043c04c8130849b027436b4149908e18bc0a4853e818318bc379409d907e01bc41d87f104fa20f441c813503fe030441e883f03fe04d40ce809c818312e40cf809d906a07bc3e481e880df09f441e88410a3a2124212874305aa20d401b832300de0eec42f88a9053a0274138826b00ee030418683d307aa0934123807f0e7e1ed42e8883880df211c4228743106a13c413e883b0a3a1e4442e83d91072076c420803710920b5441e84250a3a092c3cb8085104222a4138826b06361cfc2ef8067034201bc45f815a8ba304cc2e848c387b21e42309c61308d122fe0b581b880ef212416a88590bbe068c03b47438dae13c6278851d0f21038607b80e101d61d0a23ac4750f5d13c642e884904fa20f441f819d106a07bc3e481e903fe20e2059cc2b0e4216cc60b8c13086e02ca13ec27d0a3a1e4213ec27d09ee22fc41a88410a3a09f4461883b09e20eec454831d108e0c8c464410b908220d41dd88a904d600dc42e83230bfe1754085807b0e7e016c06181db0d0a232e31982209193210441a803710ba15b42ff88a50baa088403d863301861a12278c83b108e21141ec84c509e1230e4208835117e0c8c28e8037053a20843cb48bf84fa1b5a252c5ff094918ae0c1862a917b1f5c61545158666099428a48bb8b721cb4062427d908e20ec2c0827c812f0e3c04b48b9815a00dc34e816b032d09f628e827d0f2116a60d381a504a21ed42d44571826a00dc0f7857103cd18362b7860c8d5330ec33545bf986630d43c5838705fd09f6424827d106a032c41c430196e22dcc40c86a884fb210413e8849107e0c040ce885d106a00dc0f78635010620fc41a8849113620e43e4869c8b530cf414c427d909220fc180889b034a069c4208bab0a3a09f42d4873f0bf620d22d4cac1107629f4424883f033a2a4c44d8c6d175603b43ef887f150e1e1c56482a10b5109f6560883b14fa212441f819d1526226c0d281a718da210413e87df10fe2a1c3c38ac9054216a439f883b14fa2b046368a9304fa1f7c43f8a870f0e2b2415085a9106a22a441087968b532d24517874d0146162c4408a8b0b1a08a42ca84b115422adc56682b50e962d445b58597090221f42ce8847108a10dc60888411846310c5e985bf1106109c2d4430190ba0c0441f8849089e22c441a408382d6020a213ca2f1072290c3618426916f07bc0ab48b3907e116414147539106156c3a948b1907e02b4141430190ba212441f88410a3a1ea427c8797106a20e4410803703de05640b5837085f32d9445140f593a603d44e8418b977e2f0417c830110a502be5ae84a9015d055e01b81568293062c0a448ad959a0ad2454c841006e1b9a04ac1e902d620e2020c05300820252453ca5f10fd0a7614e8290906720843ca425584aa20ca418c2dd1061229626284f091472dec44148a1806e065a44fc1fd02510a7614e850c884f106c213489d80a201843b94897807200dc274457182d60562278c57109e106565df8bc110b60c0417c819484c30aec130486b8ede30d2401c5430efe14dc2dd85268ffb208423446cb884e2a22123c09105d20e3c12343d9903a08821ebc42708fd08565df8bc1060608521e8c49305ca126c23284ac842b)) (q (ReplayFast.packedGroup 6 0x1ae46368839152620f43e0878103be30ac3d785b30d521abc5d5810b107612c453e8835186630d41c38385168e2b043618a2f0dda03bc4dd89ab04550a3e420883b11ca1ffc33187a30c4a13a407e80cf0ade049c1e9877d099a19a4264854e815f20d441e8a93107207ec3e18ac1109a109c0d98c430d8628bc21688a70afa1fdc5a9874d01462a3455086a7115a1f542408b6b0016163416b85970aea0b1405782c3108e10dc5e98c230d7231b442486af1756124c608828f091a1bfc5a440af95821b0c517884d085a229c213857d0fee2d4c53e847f0e9a028c5468aa10d4e22b43ea8c430016163416b883516ba2d9442380e1107610dc5e98c2309022dac2cb85750d7231b43578bab158202bc39a8037107e07bc09a863502d61a7427c80b8815f30440578b490bea1652162cbd30d72212441c82c5107221142498834858b21141dd86b918da1abc5d5883f026a2d745b282c509362d2439a878b106a0614450449390e20eec41f813d0ae2069c1bc8434858b304c4228c23108e124c2a08bb70b4a1594162478b982621146118847015e30cc61a824d0f16037431347c383f6020a368c83f015a1a72367c83f026a22e22b8c571107d07ee41c883f026a0f2c11283890f1a211c35b88e5106a07bc39a86d902d622840ae8841021e1f8410181ef026a20f441d81fb0da21b3c3e187da8fc3067c08088b101711b663a886d90fbf13e405c47db8fea18223ddc1150a2d1ee63d681a8874718d42f783a28b53113435c8848886b10d42d4479b84ea0a62335cb5d095222422fdc285106916fe13785fa895b2a1c3c342c58b4e1f043c081df18561ebc2d9810b0cd612b42df8c3a83672a4c0d9883c85170b14145452189ee14823bac251013d1dc613f87488ebb09fc18e82510fc11aae42d81950d551d2641f825111610ad615a82d68e8f0e3c31c880087ef0d3c3fc4123824605fc1fb47438e6a17fc3048626880713dc2014627869e189c24f836485432f1c18a409f813e0a8219bc0a1066d1cce3ea8b688ccb1bc433247258e6e138237ec7ed0ed51bce29984388c37114c04a42df8c361d6a142c84104de0a12157c2af05bd0386423885101c11b8e21288308d470b0c5ae468d8f0e1fda094c9d302522742150c1ef026a0a82333c223083518de5bf85148c3f20fc09a87328a4b00dc1918524892f094424b40f393a603cc4e845f59146124c40c849b0f0a213a0d9c83b14fa12c40d945d1872e020a2e5cb470b2116761268c3a8b2b15043dc459397722f2a2c8c48d0952228a2bbc56b0441036e06b80db0e91142e06d87da82a715dc285400f8022003c0a942d78b260b5a114c22905ad162e2c98594875708a42ca42c587560b12157c3ab055d15d643e859c8a8321f45d2451590fa2e8a12fc25f1101028e0518880856b2b3c15a44fd94c221fa215c847103610ac41e40ed81da20fa05bc44f016d12ce3b984b2894b129441f44fb8d6221e20a1c19d0285136e07487ba894f07dc2fa42e38d76229214dc3530ba1047621e829a8093128c024410b8a82210a080c1010239020e037851d108e020c08582e309fa13ec3ce851485c7042c171806e85cb21d41e342e38e321c92159c545056505f64e989d102fa03ba159c83d09ba1dc2085c083021613da12cc6a503a100be138802e82e3211c2a28258821720d4037808304ae20ec085856d107a210401b851d0af21e5c41086e7108e230c1598844821701bc0418257108220d401b851d021620f43cb88210dce09ac138883b108e09140b88845063601da159c257108209ac13888471076091418d807682e3147441d884705660e6a085c51d00de020c41a817110760b8c4228257108e1e4408542e3908e18e431b82e30abe1e42171c847102e115426d8666826f04dc09981ae859b0b3417242b38f220a7631b8220805f04dc01741a990d630ca0b8c841006e147415988210f2d03fe17182e10f6a174204ac29d0af9020e423806f107e20e409a8095106a07bc04181ff01fe20fc0ff81ef026a19040b8837081ff212440680ff100d020e037883d01061b8c41d417189f2131a041c84700de20f440b883f106a07bc04a8839026a13740418171089e02b445887d1033e129c2a281a883c721143d18625087106a6447862082e31c641f94083812a14742ba809500de20f441a88390196137441f8135098e113c41d88b1033e199c42381ef015a1f44304869d02e2147404181a903c614a22bac6ff1089131e38c87310e19117e41e85450ade154a04ac847012a2124037880d10761fc426340ff8fba1d1c0cf845e812b0254420883f107204d4423806f0a3a113c41a81ef0c8202b401b80cb11620dc441e81a5034e20ec101816b02e2205c26e873f0e12065c1c18545104200043ca87310c42229407f45518e5e19b2294c63910e90256423806f0aa2210441a8037107e14a40ce80948aa3212440684c70fe220ea294c06f107a14a43ba883a81ff20f4384850f0a8a03fc0e24529909220e441a806f108200dc41f81ef107620f426e8847102e20fc09a852909f21f441b8870902d6151431a86210c6e2112294c7310e0d148639884d88a2b223c0e244f18e321c42260c7310c421c32186c4890619098e131829882b70574433815a846308c443f44b5807212d225dc7df10fd124e5be888288e7) (ReplayFast.packedGroup 6 0x11b61c0846c88631ae438c8402842712541094075872a10c41b24021811a008403a423f908200d411f42c18b96210211fc2c10c5908be117823e8baf0d2c32f45d18af61fbc27145298f8e14a2290c6af0a4116ce27b873501710aa63e38790850f0aa446c828682eb22340ba45a58f4600dc4204595876222822c8c73d06661c1a25bc7ed096d163e2ff87cb0e49160e41e85b90ada02f22bec7c70fc50bb61c7863905d9025604a87f68ae315ec3ac45618e6a02e44214023804607222a9c44b10861ae4226883f0dad0dbe301836e8a971b5c2ae855f070114fe0e28381097d071e08b81c68a37043c29c815c89d320f42ff8708861b308c60c8c270ac230f418640599082189442087a30cb5013602c804d05dd10ce41f81ef0865010e0a3804285af161c41c8a4314960b5a273ca870e8a2a8c35344df8e5e18e433f44d183ee067c0eb8534877b0ef43d5815c819b033442242c7906a210401b80550c61025642685871496229c54482c7012a20ea25bc8490d7212e2253cb470cd5127642186bb0c51063e2b685d6831b295452b8839031e063224dc83d022e12da012c63500f60092231c8490d8a118a24bc185007a05da249c3bd075e207a240c71b09cd11b61d484de88c3081424b411b8406046a19cc4f706710b4e169879a88b71ae437e433786660b541cc423d86460b8419b420d841a08f21f3c3e71081114626e883c886b21242bd8374884321143d8851a87bf21242bd87f109710f4e0a68451074906360c681c8879f21242bd87cc878f1cd405c42b983920cec01e82b88733016c191831e872f15ec3aa4389867e0f1a08dc11b02e50b5e36188a6858b152c2a988db10790ace2108852847b108411e427d8762122a113c5ff044d05be212816e84b715ec2f58216844b1e8c43d421f94fa2a1c30d883a842f14d446384d0836708843c840af90421e5a036c0af042e0e5c28e81b300d9086629f88d1079d085e2e880ae83d320f440b82b283bf088430681c483671adc35d8702827f1adc35d82210f21044635b86bb01eb08843c840f3806e0c8c29140bd87be20f2057c1df015e147403686b70d7608843c840af871203cc2fd80af108a1474036883d1076089442386b70d760884306877701721cd2057c0f3015e0d2c41c80bd044a1af4437884107920f144498399106a191c01b83270652198442940f3907603cc41c83cb0a3a01b441e856d044a211c35b86bb0e021c1411085ff0e4a03242f381530c8617a42f680cf1012128422d40f38a3a01b43ab40c9907a15b43a140bd8d720892057c83d107621243f8851d00da211c4248583101e138a036c0af107e07a4036844d0f2101b6057883900da0f2c3c8406d906a01b44228847107a03840ef883b015e183406786b70ffe07a435e8839107e1bb431087350942145c33f821f0d060e3c01c81110cd202f4420827d03c60e2408780c8817b044401c883f03de04d4329825b042e17dc05e883f03de04d41c9839908c208b40b5809c817b1e5441087a10eca15c4087819f08da04fc253406d815e01b43c84099802e0b12036c389107220fc09a883503de01b441e83cb0dda0b1442d89bb15821b0c51781e9109a10b44538a930e9a028c5468aa10d4e22b441d8a7d150e1e1c3fb87d50016163416b8b5d16d2165c4d5839907260f241e281df0d7a2a742588c230d721abc636886f17560f4c4208b47095220945a8857516ca167c4518541176e159405e883f023a1d4405681f901320c8205ecbd30f8211c421a8a4303f205ac2138635036619ac08587af0902274407a80f3017a0862240c7d70d32127221ac8350e6a1b6210cc3e104310f4e41c88350e6a20fc1c48571006e074c36c438585021dc2162c01500321ab2147cb7f0ae907a642486b903bf089404140ef907612140ef40af83d221045a380af072e310c560883f10721b0c549883d145e1d34051800b107629f425885d11516163c35786b915420eac5d5884918da2adc521844f109a22b452584270e96229c2be81b30fee2d4c2408b6b0b22165c2ba86ff0a822edc2b285a517a61f04238884518261e043908c170f5e042c6118595186630d41c28387106a2b043618a2f019603bc4dd89ab045507a6057883f0ba21ae4424844f158220f441d84b1152628bc3a680a314fa2a2c5508ab7115a20e436180af0ba2290c52588a7150e1e1c3fb87d50d722124426842703662d4c240800b0b1e0b5c5b585970aea11fc41f889b072e0a3c5e986b918da1abc5d5883b18862b044238c23086e038416283bb03d220d2162c6ff18222d242ca848d11461a8c2fa428f9072174435c8849108a0eec41f889b03d220d20fdc4a9169107a641f813503de22840b587350fbe07a20efc4b1109d02be56088390d8628bc426842d114e20f4549874d01462a3455086a7115a1f0c35b84270afa1fdc3ea81b316a61204005858d05ae2dac2cb85751076290c35c8c6d10921abc5d581fb188620fc09a884703be20e40fd80af0f2e2084367883483bf21045a385910a822edc2d28565051e211460982d103be2f4c38083d310e20b1441a43d39846211c41e883f026a19ac0858835062a07bc45880ad0da21f843c087d103a61f6c615803101be16cc12686a8858b20fc45884e50869077e4208b470b2215043578bab176e16942b282d11846)))) (q (q (q (ReplayFast.packedGroup 6 0x2b0414087f684db0ddc422425f907629f410f87f704be067455f422d84da08b21a2c44b0689114e35e82d507e50a1e2918093050d11460ce861e841b1114106443190820c8c3f940258a4601540124421831607cc3554407907e17fc29e4061891a018217ccaa1156d085e5ae84a905f1018610b85f480a3014403082ee880317e42f343f988ae020a01ac30305fa08542e780350f12056408787fc87e3210c2b486b90e190866266821887a71f1c3cb43c38856109427143a9875202b441a43b3821e05521d4c4f90172210a124c49f04910e9e01a818502b10e6e436876d09d620840aa410982121a221c8c221059d0e0641085a505210dde27588cf0a110dbe3d1879286871574306431b87660ec4325884080bb017442442cf8f8e1e420e6c1cd02f9047e08f884280fb045c03e4197875a0f2c1d2411f906a02b42d940318392173c0188196822b047c289811503a1085e2e088a28083010442141cf96ca228c10b8b7282a329f4229884d084d02260e7831a808320ec41f84f7033e210435c87f1059e0d341b783f9080e068441c81390f52010441f84f70d720d340cf88390f5220ec09c81a30e6a1fc42ec878f0f1a1f9c41a84030ace133c38d8847046e202c402865506ca1a24251876302a2174c275404189a2031c41a83b1006e0c8c1428343058e0a4c03d815900b60c5c044804086df1ae441d83df107d0d3613786d6859f1ae441d883f10820b3c2008405010620e219bc6b90fa50a66310870a84e71ed40d7833d04660a620a2c14504e61b7218ec4f70e6a047a18dc4b10f0a20f400181cd03910c6627488870e110c1e26a86f10dd10b96304864306621fe2159c83d019217fc32142b1815200b400842198432211a143c055097a18b2140c19d107629f4256427d8d5e13c212fc83d152612c4243405d8fde017212dc26f07a5001600285ce849f0f141e4885284931a4c1b24161830204340b0424790820ec401b8092848b1a4c34f4017802e0bfa11ec20303fe1144287423b8f8e1e4211cc0d701a6086e3e38702842f228c2fa869b16e1070e21583a7078506e639a83f083331074159418f821a06040ad40eb90921b0416740e981d603a4094418d8ec61d7c33f417b84be2954051874d145e225452b41798bfe063a0b7c2650479053e132833680870a043ae40118022010a04ac21b012904fe0b7884881e7125c41c40c784b620fa057c0f31069020e133827c80ef0ec4057406b8a4a20d2034c6030e49019e265884480cb1ac444740638d66091202ec84909c623a425c404d850e20fa025c2dd034e0294039404984f619da010c217107d007e35f874080371ad41cd401981ae142a00ac019002a063200bc01f00360632004c31d063620e400b80631092019400b806900ee0c6c0318859108a00244208271063209ac2ef801710ca210c424842504ca20e41888307063a2084010801700ee0c6c0318859108a210c357804903b615dc3c887c7108d0126004884100ee0c6c0318859108a0994421883b0d5e15ac39f81dd108e1f1c31c82e4804300840ed86e3071e02d428e879080431cfc0108067108e170c3e385f10f2204fc1108049010a092c41d4049907204641778091048e0924127823b00d6012c11c8083009a01242e7805d018d01a63cb87c7108d019603287c7108d01260bd804902f101360268068816b157c110855d019e1e7a046c2030bfe06e2032c14f0f21018e03b801710720c6c18e80630856109442387c70f22217405a879d0abe0e0423684030fca12fc369884280c7005c0048841063601dc41c831d108e15f43e3879110ba02d43ce855f0702100c40f882104d609c41888319106a00dc41d857b00c6005c03b831b107220d4300883b063a1f1c3c8885d016a13dc2bd85d90f3a157c1c0840306de19242b88805069a210a031c84500c60a6c21a884280c706bc0ed807f00c6019429f837710861b4c1d182450122173a004c077002e0c6c42381c300ee20e418d831d0722005c423838b00ee20e418d84f70012023400b884704ea09ec0cc81af1072210c35c80db053610d441d408d8e6a1f1c40f87910f3a1e9c2af83810562100c1d488350e2e1804046883a872320fc09a80b48387216439d884481b721140e186ff0fda157c066875f0ec2036c3f440098e6e1f14004438b8f7e18f20ccc01703320c44421855d0abe0e040ed852108ba0e3c37184351075066628e8790811b17641094077802e0c6c03b81d504e2210442387c7011a1f1c3ce839d108502361c8879080ef005c18d831900ee0004135808d10820e2c210807704d6210418d843103320e42218c01707161e42210c74f107e210c38786bb04421e421cec0cf0e1d0e4642e87dd10690e2e3e38846833313dc39a83f1108501de0cc883f107601dc0d0838a80ef06bc0d18076871710d44214077886a210a00bc83906360c7413f82810b9609bc4208279050209fc41c831106360c6418e84311092177c03b84250c8a0e741c5839108ae2114207807f00c6211c32e83770bee005400b883b106a210c2b1871908421894357846705de06140188769092917de4248425081e01fc031842510860ddc32e884510721c6431284670ac61b940268091048e07242e7824f022e05ec0bb804b0091172e41f81990cf512562f784ec886309bc42084311085) (ReplayFast.packedGroup 6 0x68c44c8835094606dc024854d047e17741fc848b1082208407180130ad6210a0dbc8430b6506d6179851d0dfd038e0da81b701c50bce42181bf0432211c0cf8835108203640d081a306f203d210cc83d108e036424a87c70cf2127c10c423d8e3e08f20f8c4f7080d036642188470be20c5c42385f1037e0bcc0cf8835094616cc25080090bc617740f8839d01b215d20f8c5b301ea0b3409c84a30bc60c8c24f87c700ee00dc2f887ff0be60a14149827f0692030426d822103a212e40f88630862f21042ba86bb0e1d03d625185b30bc6127c3e380770be21cec07a834911510bce423883d06861f1c41e849f09420c5a074ca431356106c17983d70f5a03a41e843978f8231b433743938bda1e84240431781c219a42ff856d092a02f410c84d70db50a761b58156837f06fc24f4247827221041d8803709ee1ae4158834d048e0a4411b84db072506fe41a8577108200dc42184a309ee0a7442385b309421f1c2f885f306460b5403b882b03be20f421280090bc622a41a480f5044204e425c85db058e18c418b81be869308dc27b80370ffe076c35d824b08f6141c266804d0baa174c1cd41df85c6077a14ec8430ffe20d400d86af108e0e5c14e82cf0b6613ec2b382cd0a2614cc1a488590a8d05de4208177010507364d5841b106a0f5c0e6439383a207c42e7812082ef04e41cf8393048e05da2bbc847108617c424e85758f8e0892289c83d0ada07a428944d58752172208dc83d0ada13542de811a8ae313dc2c8456b8ffe189409587190d5e0f9c332861c8acf13ec2894563909e018207fc0ff1059153622b85b50bc5152627e823901d5136606784d8806b07fc0f78035033a07aa2a0c55d01d5103e42281d107b2103c26d43bd877a225a29ec84f00c22e7a29bc83d102e190a026c13502760132298c04901fd14ae09c81968a4b155c026440f8856103a11fc2790896175a0e3c841077620f411f829303920af415f81c6891709e4245426d8efe09b2284cb510a1114563e387e2802f2d244208b65039e228c00b83d68a2712841c4450f8d621d6a010c13b026a008209fc841001222a411982350536016c2f185d30bba076c038813e8a171ae42c04509892e12f2282c8490d820f7a27ec7c70f390ffe42287ff0de6033a1d9c53709d9023e07383a4804f009c04782ea81f720ec3ff80fb07fe0ecc2a744658d721f9a211c6fb08c908c6319810882a32afc41c86c304621b2c0a8842289bf0ebc0c742f18f8e137a02fc55d0f2500f60c2803d00bd065e1a5819685d70bac45782f089d71ae440e44e988961c1a270c7c509c101ae0358834896f0a3c26884b6806721040e4833b064600ca25ec637097a13462e08b64857709a40d7419390820aec0c9429590820aec11a8294858b11341a583a48237153408d82c484cf099c27e8a430835038e0718838884729f4211883a88a30f5c52186668847208c22884b1152a0f5a1d1c3bb07450ece0fb83b2881f19743f7840e827f08dc3e387910fc6088442e88390c66173c2a4815b0d720da41af813e86931dfc26683490992134220fc41f08461c9a019c0330c5902ce3eb80b289c71ca438b871285f71fb435c876a85eb173c17a82fb0fd5134642187ff0a61133e31287190a55132e11a82608447088c27e8a430ccd09c600584310b1a065413844bd9702145225dcb810a8112de5c0857489332dfc2a044878faa121a24bc7d516d511fe3a5848688a32ad43fb40a381462a2a218c0a31519002e051800a885b1cac23f4267909a10b2111c223085900c609a8030832f099c0cb427386f209ca1c2c8ab0709109e21284ba87e3125c42143cd8d72160213fc27f08610d161a288488703114441f420d879a083219bc7a307010b7e25b884885af174442442b186460fc211ec7fb0ef10816102823c84d309a415842b5866e2122063c0c7107d08a635882de81ef037c07b421f8e32033c2014191889616fa0bbc5cf02ed05ee10f82b50aae2b04521817b109a0b5c0c88a8d045222b453e84e6856b052c5a4821f0f561e643e38846843f290c0bd82310322126415a884d084e087a24cc231148605ec24c884d084d09c645682288297052c521817a8297002c53e8a8b0b1a162c25e84e6805300b40a58271005112f642682d68957088c2c34499951a2a242554195907a2a4c25882f8832708d424c419180162a342c64161877605820c5c1950322064c0c544bb8856138a25cc1f703de0082187c30f05c901ae0f7806a894f129c42044b396ba2d94234449b8a0a140c33f420b8dea12ca072c287021a055201dc83d0102082c24d81bf01ca00ec0e444ad8aa60f7a063c557018d125e3ff888a859b08dc3128284839b213c16686970399048641d85ef024110062b685e908010426084867e892b20f42b685ff0c1111a63a988a2824704ac09143cf90920b54225855883eb0ca40fa87bc82eb09bc22583a481ef03dc2e2417390921acc1e740e382ea05ca01dc03b01c500460d78277005600421c8c7cf108104b609684688433086442340d381ae034c1c8403587521cd2001c845177e2f04181885b0ed2000c01a407d80fa20f20dfc83d00f201440df44878b2e16642e08b6884bf213425d842704bd11f639a86330cfd11b60d7833d0fb1106e426841a88cf11f44204377887a11144294281907e)) (q (ReplayFast.packedGroup 6 0x20d432085b280af0074424806b108e16cc03b82e30ada1294110800109ee101c0fb8179004e009402b884480ef0b8c03b856d094a08842ae80cf09ee101c2f685d9003a21240178425004e136422e86170ae2138c1c587370c7612bc42a86f90ded00be42388430b6600bc41a8027003a21242358843108213dc39a84fd01a61362050c56501022eda044cbab0b462edc5cb85088103126426884ba805f210c41e802f00ae211203bc0d501ae157c076402f907a20d42ff856d004e13dc252804d0baa01dc41e856d09ee12940f885ed0bb2009c00e8849005e210a03bc84305c6088400085b3004b20d44208037077600941328323012500be2af855d09ee20f42ff856d05c6033c26c84e308ba15c439b838b095e21542dc838f0b062024042855505d61d9c1084027804e0074424802f106a19042d9884280d70b542d98842805f00bc2ab82cf108d00be4218835005e211c035801d1092009c42287ff0e76210401b83230f8e002427b87350f22044406983d30be201dc19b882b04420a4c11b80f508f6030426d825906c901ae2d98842807b04cc2ae84a480772aa455580f70b8e0fda017c02f1082211c3e3884309fa0e742af8790805f210c41a8037108e01ac013800906460eec27e802f0126034c1ce402f96ba20d4423801d1092009c035884309fa0024057802f145e26ac521841b02a21b0c55f8a95137629f40e680b717561d34133843109ce22b45cb803d176e15940bd84870e662d4c25b85a3006e0c8c3e38c6d1886308c069821f169218b40608089064a03a408584c3062a11c405982e706162efc5e08303084500be00482d50f8e1094040874701420cd401780910076177439a801f09ee21cc26c40af906a00dc19183bb0ada13dc0f88179026607dc00f8093004901ae42185b2804f211c01380698aae0aa202bc34301a606d2029c1ef0ec9011e04c884106060bf442d82150b9e063c3498635104212d2013c0271082210c42384fd01a6087a013c053003a21240348835015a211c27e81ef0f8e01dc09a803700f60c8c02a8031015e01ac421883d00ae211411a802701a6087a013c1ef00f6024c28683b90622011c0134069908e01a44208843107a15b427e8133843e157c25240db83ee20d401b83230776007c049813700490316135801e80d320d442188470f8e20f42b684fd00ae211403484a503e213dc39a82e302f2157c0fb85ed018a07140678157080612fc08786d30daa153a02bc8430be2034c0ef4053908616ca01ecb5d0e660b5a011c33b007a072200fc037077608cc373401d9086211c2be819b003a211c2d988350092008c01083330af61fc41e187c7003e211c0cd801d0b66008441a857b0fe20f0c011873b01b60214099823a803f21140298791003e1e7411c854900ae0882099c55d0abe1b0418b88cb07b9036e420803706460ccc17482a5052620841e94053908200dc19180490666124c31688a903260ab4152823300a60ae412a8133031d008e00e85b304f6008a02bc29b03b603cc18b4023803a211c2d982650476036c420401d908e15f400e402185aa0b641ef401d908e15ec00e88450fde210c2328805101620d40cd87c70042207c3ce82390a9219243d086c109ee13ac10d84c50b6619042ec88550e5a0d940d681ab088500764218847003a04ec11d401d8336008c03c8847106a16cc2bd87f108ca201440583c30f8e008440f879d0472152427b82d50c821764105829b09ee00743f8850b092620d42bd8841027e00241918037115208dc119802500b607dc02b8429037605941d184c50a7d008e4238493106a063c2d988470af61fc423288051016066c2498021103e152427b82d50c821764011820b8c7e1e9c1ca88550e5a0d92011c841027e002419180370c5a024c01140c38c9e030a0cdc83d108e142c421413190c604c205bcb5316ca11a2014c1ef026a00a405b826b08c105860f7803702c10086423857d0042210a079c08508d903ae41e8079113a11b40d181bc81b709d4199850b107a15ec3f883c30aba157c36080eb01b60a6c0cd825503b60e3c22e4021908e15ec3f88465100a202c285883d0786008442080f3106a128446087c7003e1e442a4879d103e0e2c11084f305aa190435c87a7062e17641098395010a140423b820b0a5d0086421857b106a0bdc25c855f0aba07dc01080f3108e0d2425186c101d60bcc16a82210f8e007c2758077027e2112086c835006e0c8c119810d00b60a1a17bc8470476210c2ae855f108e1414079839f108a06fc21e8445106a0d242bd87f105aa0f0c09d803706461cec1d3800905df05640c388350c5618c4163807905ee0c4c17743a78f8e01da1cfc84706920eec41a80f30aba157c42385050c8215ec27b85d90fe21194402880b05aa1b0409d84a3027e1d0431f84770442207c262865708750d2641e850b10850c5e36085b685e713bc2db85070ba9039641a8841064600dc00480e4804b20d419180370776218402d802481e7211c11d854a80df061407983a700de208411b81b085bf08dc41340f7955603dc55440dd81ba037c18042d78c6e07ec28441bf802606fc421405d909215ec02e42199092203c16b41bf909215ec16f41b7899e21020dac2e30be20712071cb470582123425d40d9894e130a009c0d9036a0f2c10c81bf0342) (ReplayFast.packedGroup 6 0x211c0df8035002212540ed82dd034e01cc00280430bd21734306848f038a186442088450f461e6441781130f8a1842021c5ff0ada179c2af806880771cd41248365007612540a1831c8077211426683b3069d001642284cd0c9613b418d88df0a36001420740298052211c2f9803a8053211c0148043086a210a014c029007620f422d88428087010c0108735033a135441a404184de096c209824e8053010c01088490e6a00a40ce84d5106900a6424806b0086006402b8083107a17fc2b68735004200ec0df87c70cfe18bc34184f700ee015c01485690076010402180190042053442481bf01060ec43e380790e6a1a0c064864d0ca209b203cc7350752075c0d281a701ce0b1a03bc4090856190c08a809f106900a642480430032020c39a8021007606fc3e3867f0c5e13dc02085e510861ffc41a82cd09b600a403c40579092010c010884100ae1d3c03b884280af210402b87191085015e24a804100be210a021c0190042113421a8842807f00fc0a24041908e010441a80430082210c41a803b003200840a6883d04320bec03e803b1086127402b407d908217cc1d6813d116e0dac1b6840b00da069c04740578be215d2020c843004200ec00c844d0b52182a01dc041106a00ec021c021023e17240ce8435108500ee00c803b0aa610d44214041908620f401d850b108d00ee01d80211092067400c844d023e172441a403b907a0ce44218845106a16cc00c83af004207bc0a6803b0032212411f8735107a0b8c2ff802109ee0ebc2b6814d0e32100c35b8041107a15b400c802110921134021884703b21f1c15582b280830b1442382210a3a01f42c785e70802032440485ed02a60e54343821e8077210414288b7027a09bc08640218076031c42184f700fe00ec2bd80210fde211c02b8041012220d401b801907620ad435c87350aa606fc1a682b10f8e0a4c34082470d4a0d9203fc0910032008401d857b106a0ad42a9808306aa0d5c0a785b280af00ec0434041808200ec0434041803200ec2d980210af60ad42a98040804313dc01085b310850086422808d008200ec41a8019011a210c3f8809104de0c8c09c8037076201fc2bd8553089211040108057084e0282020c8350032210c048803704fe09bc09c83b10c5601fc01d8041086a00841a5829b023a05d420a83990656093a050c1f705dd024601d8841010e210a046c03b1086021e27b81b880ff210c41e803b0a16211a03ec51d07960aca03bc2d50d7a204a01dc84700ee21142f9803a80ef212400c834b00ee01f403580aa80fb13dc01d85eb111101de42180191092112c2d9406f96a2085a034c841108a210c31287ff0e321e8c1ff81228077210c2d9803b003220d442282cd108e1ffc03b806904de136c037813907621f1c4248191064606fc01b84f70e6a01f439a84f7108a1ffc34186590d1e08f41ed407d85261a041b280370d4a097408a81d10302080c2ff815b0242067c03e40798e6a13dc41e85ff022a0d9203bc0191092112c2d9406f906a01a400c884900de020c1aa8357029e16ca037c8490032112c2d94069908200ec42388450be21c6439a84f70e261aec2ba405f8282210201dc03b108500f62b685ff0ba900ee00c8139106a0ebc423803d107a00ec01b862b00be16cc01b8849053610941d7834b02720b54225817504de21641e787c7078a0f240d183e106560e6413f846f04660e3c10086950d09017e4248019047e16ca01dc5b30032212401e883d108201a40378b9716ba12a455f8b47145e1d340058a7d014616341d5859b07ca0d2c09c8847075e1f1c54a883509be308c6368bab05aa047442c80ab04be19145a883a50e6a085c1e283c9048a2e7c210803b1766167c17c8bc7115a20dc013831508e2210400c81390d8628bc41a8abf175613dc38786bb0d6e290c02f822503ee304c04c824d083616ac1eb82e7109e0362037c44b0b6501a600c8849047e16ca01ec0690b66006409c8835075e00dc315856d10920d2c16a844b023a05d4137832310de093c209803d03e2029c06d4069908215b401e405f8c0a21da02bc5350abe1502028c8450ffe188c2668612805f09a41394019908e01a400c8842804f2eac050401d86ce0d742ac4019803200bc00e8849106a19042d94019803a21240358847003216ca011c8410776064c0c7803700460cec35680bf0c59006600c813b059d006600c857900fe0b3c2f88220803320d403f802700920ccc00e8849005e109403b82cf005e0074424842500ae009c19981a100a204640ee883500fe006402f8841006e13dc2af80cf00f2092c0428091011a173c2ea878900de041a03cc1dd0abe033c03f881d044101de03c82cf044202d4000847280bf0e4c3ff84f70dfe1e8c066836f0716017c3e287610ef6157c05a80cf0af2138c2ec88548033009c024833300ae13dc00e8849005e109414d807700f200641b7407f906a015c4228027003a212401784250666012414d84f700ee01e400c851d0f2101e60ed80f304950066110800108e6006203bc849084a0ccc024829b01d60474004820d1082007c01b83230776177403b8193009a080c0e3405180f201440de4077801221041dd829510920a6c1068333084a09cc075807f0346173c3b981bd0546056404380bb087a0c24393862c80af00bc02b801d1092))) (q (q (ReplayFast.packedGroup 6 0x8dc14687ff0f4605540878438818b058c08240c1827a09ca05fc363116d02ee32e8005000220fc09a8735006e07bc1c0883d108607b421982830fa2081c0cf88470f8e092430486270a5a16ec43788b70c6a043c0c3854f0f0603c205bc005107e04d439a88430e3207bc1c0883d0196102c2ac819f0856211c3e380b30492008c17284d3099216f410185fd0fa2117c368871109f2033c250851706ca049428c864d0d2212bc41440a38f6601e460b806b00fa028a05ac609107a21141788551102e127c26683d902ce0e6a040c89702a901a641e84b1152614ec4488451109d010622c81e0807b01cc0814023849202d43134001800a000441f819d06f615f442340019086211c41e8023079a0002011c847107a210c42285390ffe1e9403482e305121f1c3cc4001800a20f44238843107e0004011814d089a065c01e8840802b304c5cf8bb30542002442b80830b62130c0358891055e213c02e83d7091200542ce402d907a137440b80808047211c3e387e2801f205c0114001800a210c41f802d0d6e1f24002883f017611340a68847107a1f1c42182e3007a2104000802d08fa128c00781e0805b001441f80bb0696211c421883d007a21041d6844d029a0dcc3e382e3000200b40f381f90816106420b80410c420f1a020c44d015a0b541918040805b06940d380e70059000639a834b0f8e000416d8233016e08b205dc8470f8e1f8a05bc7b7071e21ca016c1a7034a09440a381d5005a07141c184a308f900f61718605051200f43db40b5861e20f201ac7350f8e037c118849f0c4200d2059c6070e6e1382057c83d017a07bc3e8402f834e069401740a187d620fc0d381a5113602b4191873f03da104c1f0409f8e7e104a049c83f11362f4c2d385ad00d60abc02e84891876215c3e08593173e228c5b2826705022d42048c6eb0a21023625580cb1375020641e854301f2067c18c4077889e1cc413e4073907a13e431087d10a8a1c22038c83f089e22c2034c589108900ee241803a80c703441968320809b09dc32f403d89ea124201dc06900e500ce39c84f509420812014c3230e7e0c7a012c73316a202245b285a7114616b4013809e804718e439783068037126400d8080803f0a3c25b801b89520b2a009cc19055e01f436480a08013304c04840059086001435783df1086001439884f700121abc27480051086007c00988450012210c29588470046006c27b8843000a148401d8256804714ac0148004803f1484420401b908616cc002884700262114004834b1086006c27b80630bc20d1200dc3391079004660980768013210c2d98843000a148442084f7002621141918025077600dc0628847011a018c004829b023a007c049862d00360afc0248531057a06bc2ee80710066045c0088025108600142908013108a21041dd8323006e211c04680090126190400d8531018a01242ee801f053606bc0388033022e13dc19c852504060d1a008c0e5004600f40f9804d083e080c00881c103960dda012c843000a148442084f70026211441e856d067217fc0bc85d5018a00940148846811b21242bd846280ef01dc364848900ba023414540a780d6029a039c05d055d01be0378bb30b4e01cc2d687c10ddd024660b80908157167c33e85a7072d029e05082ae813f01ac3e0809f055d028e61d828b0143122402e409f8ce20172048cc1300ee1b24244805d055e02361078c230b61021e5ae859b03f611fa041cbc705cd01fe3eb85ae80fb1f5c61640798f0216ba03bc781185901ce5dc8bcc80df2edc2d1400b80161632035cc6d0afd01a6636858480bb31b4217405b801a0f5202bc13502c10116006826880870b0423a403f821205240e8401b800a006c3e38515007601940d9403b90820c8c009884500120eec01b8291046e007c002801b0a52143c110882b09720392014c83d102e15b40f485ff0a521ce43e38639067e0e24084861507b1004e0098847000a210c11480290f3a1e442af838880531f1c423401f90820a6c00f805a804304ac30e401990822d1c03740138052004c002844b00b9004e00288430a42001400c80210052012413c801310820a1419183b1006e022c02e829306ae115c2ee82e100b601c418f82a702ed00864238005037e0bc200cc005003214844214019908200140418847037e0bc2009c029000a004c225805c802720f40098005037e0082009c8430052004c00c81390796001441e803b008a211c40b811b007e210438c805e807f0124041835702dd004e002883d1086004c01dc849102205ca009c005108e004c31c87c70e5e19fa010c731004100a642185b2804313dc1134019800a08fc02e401181fe2122002c00510861fc44238029003200840a686b9086a12b43b5835706aa101441e81ff106a11640f781ea800b008441a802900322124002883d033a22d41aa835708b21722002c849000a211c0148019069617cc42240058042006427b814d0052212445a8847069621140df835506ae17fc002883508b216540c488030022008427b846b0ac1004639a8011006b211c3e380e1022a0d92008c03f0ee90016014801910920d2c42280050ffe210a002c835108217fc00c80210052212445a8847069621140df803b004220d40f78029003221241aa835708b20d2c42288410bfe13dc2b6814d116a) (ReplayFast.packedGroup 6 0xa2c261805d1756122435782f1001e30ec24f83e8806b21041c5871910961e9c45d84530ade151409380bd0aaa1824281842b10121fd40c68075081a149c32e812e803b20f40598735017213d440f87c70716212c3d38651117615bc1b2850301790026002883f03de0e0441e884300120f344234013808220fa004c009108a211c0028001107e007442081ef070220f4009846b10861ffc39a8035107e04d442285f10e6a0114235803703de06940d38251067a0de41218263045e08dc09885cf009a13e405c404d830e060c41f803703de015438e83270652066402786af02e2130201ac1e509f202e2009c843000a20fc39a8013015a13e405c402f893e1eec1b240139086002442287ff003a001441f81ef070220f409a80cb05061f440cf88470f8e182400987c7108a2104059883f0506069c0d2819f03de1f4439a842b0ae6127c01a83650a8a14cc35286a107da22ec3d0881f08720ec407388688027004c5e982d50ab20004002883f026a0a0c0cf81ef070220f43e88609034e0694219820703da210439a884301960c8c014873f013e0b1c1e083bf076e014442981090cea02c41c780908027001441f800103de002409a801d108200dc42188450ffe0e0441e87d10506067c42380b50c1210dc560808d145e032c4dd822304e210c40ca88ad169211fc5ae883704be007c608801307820ec40288c4301ba308c0124013800a20fc00081ef001204d400e8841006e210c42287ff070220f43e88283033e211c05a8609086e2b040468a2f019626ec1118271086206544568b4908fe2d7441b825f003e069c0d28433182222840c4816b1006023c1808c4318460092004c01d1082001441f800103de04f4004802f008a079405282728013001441f88430e6a002405684f9017100265ae800500020074560883f03de0e0451780cb1376088c53e8a870d1a02342188195115a2d245a8849704e211fc25b8847026a210401b86350312026402b885b077604f441e84b11526210c361843305061f440e9819f034e290c304866707ae073c00d85a1011e310c02682d517a62e5c4d580e9173e14ec2c982a10f6611c40048437100601fc0be830100d6094c009404d800a20fc0008135003a210409e83bb006e0a0c21981d3034e023c6218ac1011a28bc06589bb044607bc1c08271086206544568b4908fe29f4543868d16a2125c25b809900ae216c5ae8a930d8618d4521866707ae073c00d85a1107a081c3e88847030e18ac4378783009a001441f800103de00744208037026a18d40c383bb0c5610cc103886f0f0622dc14e836d0ab207d428681990136148a026cc1300be20f42588a930cce0f5c427819f0c122d24420842b07c6190c61181f502fa0c040cc8891013e2e845e9804c80bf15645cb8419017e02841648c331846024a026c59300461f0442b80a6804726ac15b401d800a20fc0f78381107a210c00e83cd108d007600e88430e32114a00ec023003a210c002883f013a013442388450ffe07bc31287a300ce0e0441e80cb108a1c6433187a3036e13e439a867308f2145c264812507e101364218005107e07bc1c0883d026a0a0c3e8819f0e32017c423403d8c4a1e8c1b5836701010076002883f1086007405684f90e32179200ec001000a20fc09a8283033e07bc1c0883d0fa2008c21988470c1206940d3804d1886210c38c820703da2b040468a2f019626ec111827108620654456809d168e11fc53e8a870d1a2d4424b84b710de02642ad80470e6a018c32e841907c62e5c00e8637182601b438c883d0d5e00b4032881709ba00f40b6406d9756308c04180ab17a613940248333064207841da818705a60da40ae4063813a001441f8001026a210c0f780470506067c1c0883d0fa2008c21988470c1206940d3804d18861c64171820703da2b040468a2f019626ec1118271086206544568b4708fe29f4543868d16a2125c25b886f09621b0c2ac842b1846190c1a7821d1826018c54989bb07ae290c3334063909e0b0407180630f8e019431c803308a9018e5d5802700da2f4c2728063009204743f581e10c6a0b7c169406d8f822e5c42b8b9f00d9020e3e38c33186a0fa41be83870d26127c19780970d1501b65d980a680d320f435784c700ca13740394023800a20fc4218023015a1c6427c85e480470274002883f03de0e0441e8843026a0a0c3e8819f0e3202dc39a88430e320014000883f03de0e0441e81350506097c04e8b471582023451780cb1376088c2188195115a2d7441b801900362d4453e819f0fa210cc254827108fe0a3c2588a930d86026402385a1108e1f1c30482490c4e008c126802d08562eac0138559172e00745cf8c1300d20b4415080790106310c1d7806d074a0e145e987b3182e01f4364803b186e308c61340838012020c26184a7109e0f5c5218666816f211c02fc60900bd01b60f7813500da074c0b5823706d20ef200ec625003a1e8c1b58080814f16843d985a7182e16c46138c3d014d027642187190e6a027435e82d50e210276002883f013a210c38c80b7017602b427c85e4816f02dc04ec8430e32114c002883f008a210c00081ef026a00dc06380a5018221143ff86250f4610e40d8810f02aa0a34131809d08b2094406240c7800a20fc0228001006e210c0f78135050607840178263108a)) (q (ReplayFast.packedGroup 6 0x2d24521810f135611fc1a0809501de12145a88061092e12dc013859f0f820b4403c806b051601742448c3b1846215a007c03702b20f0440f4007801e0b0c002883f008a004400e81350006211c00b800706aa0d5c0094007800a2b040008a2f019626ec111883d1086211439a8bd3182202342188195115a09c45498c43000e13e405c4007800206040c4880302fa061442d8843079a10dc2588005019626ec41f81350d8628bc5608433050629f412f8a43090e308c33383d71356213c5a98497096e001c451801b01562eac0b880330369005e0028001006e20fc09a81ef02b20f042ca881f108d003e0088843003a211441e8005000220fc09a8037000607bc39a800f089a111c21f83ef07f602e432484f9108e02cc3e385f1007a08ec40f810110421e8445088bb015e021424d838f05da013c17a400f908e000401481890302001441f87351582023451780cb1376088c2188195115a09c40438b5d00222f4c00e8c11108a20f400188430d8610dc1e687c710060bfc0188b49106e0a3c00b80a9014a13e422b802f1886308c07081d11486199c365868d001e009200bc001005206040c4801d108a20f440182ff000a2b040468a2f019626ec1118431032a22b4138808716ba210c41f8135002200c45a48837051e05f41e68437030a216c5e987ff182212c4549803703de1b0c3e8828314fa067c12f8a43016a2d443338089002e0f5c2d38027109e1f0444880791742008c3d98c1700fa30ec01d8c371846309a007c6af001d00c642285f10e6a1ffc38c81e30a660a62014c005000220fc09a803703de16540ac83c1103e211a008c843003a21143ff883d000a000441f8135006e000c0f7844f015a0b54368807106461f440cf81a5034e03c4014873f0c1e00c40b480110116211c19b86090f8e1b840288815052d00c641e88450ffe05640af81310782043c11b86250a9e0a5c2de812d102a211a00ec005158202340008a2f019626ec1118431032a22b441e84b104e22a4c41f8135006e000c42181ef0d8602641a5835306a2015c45b86351886211c611845914fa216c1b0835b06be0f3421987d1150e304c61981690d1a290c243866707ae213c5a98497096e00445e9801d107e1164219820703de04d401b86350776015c02282bb0026012c21f803105ea010a00ecb5d0966010400d86af175601bc00e8ba1169203a2020cbd31582088c543868d107a12c44278b53182620fc0f78459108e0f3461183bb16ba12cc39a801b0b42169c4d583f309e21c740618b4916e619b402040438482132a01fcc23108e20f445980ab033e2eac3048537102e18e401f4011907e1164227805b0e9100261fa83ef03c9000e002883f0012113c2268843002221140218005107e0024421844f03de04d400181ff06e213e439a80b88087210438c87a30c4a0dbc1f98391003f03f41ff40038012211c0088037108a210c41e80030e3a239438a871b000a20fc227844d0166210c0f785f10c92207c11d87c90f5216e441080f1020203ea001c005107e00242278bd300223044560808d000228bc06589bb044610c40ca88ad003e2d2442183f30d5e1b0c423844d108a20f435b8a430cce1b2c346814b08fe2d4424b84b70112169c5d583cd09622a4c01b84370ffe310c0f781350bca207c31089ab104214cc03d88a10682000c0c48a7d10060f5c09485630456009c021403d907a205c01e404397421f045d980a2807b20f439884dd045201cc05c401f908e001441f8009089a004442287c70dfd0046002883f0012113c421801f10821c6400884f90bc900d64208bbf17821aac37d86cd03fa063c36f817e8023210c002883f0012113c00f88410e320fcc35c8453089a01dc5d5808d000228bc06589bb044610c40058ac1168e0eac5e98c43087e111c0f78135086607fc41e8a93032a12c4456847f0022001400f84330012210401a8846802310345cb803d07ca29f46098a870d1a2d4404485090b4e011c60986c3031619f452187c10cce00441eb8c17109e010a023c6350072304c4218005107e113c420871907e61ae4226807717562d1c5e98c430002032c4dd81ef026a1b0c5178ac1008e119c33e87c10022290c60b86670f660f5c29e8bb28083304c41e84b115262eac1118a870d1a2d445b288a3004e1f040088857182e16c43d9806b17660a2c5d0805d112212244278c3b0f7210b201ac41d0856001441f844f089a07fc41e80b30406210c38c83f30d6e10fc223800103de04d439a85e5053201cc2b7854509fe190c198881f071615543d385b9041214bc3f586cd104e18d200fc01f000a20fc000813503de02644238009089e10fc2238843006e04f402b83bb11420114315818701820cf4052804b08661b1c19d82f503fe090411a826106fe20f439a80bf0ede1e0c1e680b9081a217c27a81c31095007e4238005107e0024227844d10861f1c39a80b909ea13e4219881f0476080c0ff883d079a02cc01a8005158202340008a2f019626ec111883f0012113c4218735017213e421981ff04e210c40ca88ad010e111c09a81ef087e1134423881f1042063c355883d079a12c4549820316ba2f4c62186c314fa2a1c521868d0cce1ccc1eb801f109e2d4c259801b0b4200745a480e91742164c3e08471172e14ec3d98c23117a16c4186806b0822) (q (ReplayFast.packedGroup 5 0xc4218005107e07bc09a8007108200040ff819d06f619041b880a9014a1c641f987b5108a1e8c3128391003e0dba000c0071082000c4218005107e00040f787190012211418287ff0f4618941f38391021e14cc010889702aa0e34005879301fa212a005c83d000a20fc0f78135015a01c43e8819f0c12211a004c843000e210438c8005011a000451780cb1376088c218800b15822d1c1d58195115a11fc41e84b11526000c41f81ef026a1b0c04c834b06a60d444238c2308b20f340f684330fa20024103800d0302216c52186670d961a345a88497096e003c5e98015002220f440b806880232eac0088089087e0fec1f986b7003a304c2d38bab17a62d1c11186670d961a345a8885b188621041d0823b0202182404185ad00d60a2c02e84891876215c3e0867d172e12f2008c83f06a60d44611834b188607bc09a86c31582004c0158a7d00220f5c609884f01c602ac00b8c32802b003c5e98005011a000451780cb1376088c218800b1582001c5a383ab032a22b423f86c3107e000c1a9835108b2003452186670d961a345a88497096e04d40f780990302216c41e87d1108e02cc42183cd18460d2c62188410e322a4c00c87350c0a1f1c00d8249049a005403b838b0dfe0e8440f823b1756304c4d581010f4e01bc1728ba11012129c28f80ee802b001441f800103de20f409a800306a60d4422c87d10696310c009803f0056005200ec7a30c4a225c008401786b20d6c14f40158022304a007c005011a000451780cb1376088c218800b1582001c5a383ab032a22b423f86c3107e000c1a9835108b2003452186670d961a345a88497096e04d40f780990302216c41e87d11086211c1e68c230696310c2588a931082113c038801314fa067c015804907ae18240088b5d0032213c609873509521f1c00d889104921fd42d08ba1005a164c5d582d1172e0052006c005107e0004001835306a211642198207108620f442383cd18460d2c621813503de026400388410e32023451780cb1376088c218800b15822d1c1d58195115a11fc2588a930d86003c31a800d034e012c01c81e100e206a402c843f00ee2f4c60983f3175600d452186670d961a345a88497096e02242d385ad00d60a2c02e84891876215c3e0867d01c6213c53e83d680230d841ae8154801f18d401587b4800f210c002883f03de04d400381ff0c820dc427c87350171001e0028001107e04d40018843011a28bc06589bb044610c40f786c3158220f45498271032a22b400e88450022001c2268447087e0ff4423803d001e06040c4818b100605f45d58845086e310c5e987ff18221f1c40f86ff00a6) (ReplayFast.packedGroup 0 0x41d88351072001441f81ef026a000442488430d720dd43e487228003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080408008400000040009000000000000040009000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080408008400000040009000000000000040009000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080408008400000040009000000000000040009000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 84, 87, 102, 156, 159, 174, 202, 207, 219, 226, 235, 250] 0x400080408008400000040009000000000000040009000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
