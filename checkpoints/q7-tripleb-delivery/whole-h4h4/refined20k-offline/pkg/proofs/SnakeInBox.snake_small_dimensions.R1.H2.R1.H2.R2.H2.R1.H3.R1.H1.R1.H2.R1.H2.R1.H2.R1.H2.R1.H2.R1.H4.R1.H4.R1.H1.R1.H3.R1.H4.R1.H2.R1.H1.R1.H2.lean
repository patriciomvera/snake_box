import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xf25dd256)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1626bd296)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13b846)) (leaf 0x1e635469893)) (.fork (leaf 0x18628c41803) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x10d613424)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x2b5)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x142e7e284)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x130830)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1518f2)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13f8ce)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13a2644a893) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x117e2826c)) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1cc31833) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x14785e)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe45c1380))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(start h 2 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12e8ac)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14e86c)) (leaf 0x2023fc7b8ef))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x12f65727a)) (leaf 0x1b634c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13583a)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x149e8c288)) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1328b4)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x10218428821) (leaf 0x181efc2a8)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13b66f280)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11fe38270)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x15b6af292)) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762b45582b) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 31 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12d82a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x165ec4298)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13c8c8)) (leaf 0x1ea3746a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x110619268)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1b435863) (leaf 0xee19c2b847))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x146685286)) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x103e003fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17aeee2a4)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13866927e)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11be3026e)) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1de3ac678cb))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1566a5290)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1101a7) (leaf 0xe75c7250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x12f8ae)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x16fed829e)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13365f4bc)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14224446889) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x114e22442)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x14d69328a)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c48821) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10ae0e264)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1887092ac)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13ee76282)) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a844)) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x15eeb656a)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 28 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xf45e1258)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x164ec2298)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12964b276)) (leaf 0x1e635c698c3)) (.fork (leaf 0x19226444809) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x10e615428)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x2bd)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x145683286)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1025fd3f8)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1776e75cc)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13766727e)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1378be)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x153ea028e)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 26 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(start h 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 23 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 56 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xfbdf025c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x16ced229c)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13165b27a)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e27c4780f) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x113e2043e)) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x14c69128a)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1822844f89d) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x109e0c264)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1857032aa)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x141852)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62744d81b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x121e3c272)) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x15deb4566)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 53 7 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 2 (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 49 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xf85e925a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x168eca29a)) (leaf 0x1101f7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12d653278)) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11161b268)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x148689288)) (leaf 0x1d239454869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x105e04406)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17e6f52a6)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13a66d280)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11de34270)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1498e2)) (leaf 0x1101ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 52 6 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 27 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 24 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 31 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 48 1 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xff5f725e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x172ede2a0)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1346614c0)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1368bc)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x14f69728c)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10c611266)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x18bf102ae)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x141e7c284)) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x125643484)) (leaf 0x1b6354698c3)) (.fork (leaf 0x14622c41803) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x1616bb296)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 22 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12c8a8)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14c868)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x128649276)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15224444809) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10de14426)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x2b9)) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1438d6)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x101dfc260)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x176ee65ca)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x136e6627e)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x118e2a26c)) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x152e9e28e)) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(start h 4 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 56 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xfb5ef25c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x16bed029c)) (leaf 0x2023f470881))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x13065927a)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11361f26a)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43584d) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x14585a)) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4e899) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10960b264)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1558fa)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13be70280)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1398c2)) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x15d6b3294)) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec558a3) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 53 5 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 28 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 49 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xf75e725a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x14d86a)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12c651278)) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110e1a268)) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xda1ac2684b))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x144858)) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4b88f) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x105603262)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1538f6)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x140850)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b817) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x138840)) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1576a7290)) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0xe7dc8250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xfedf625e)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x150870)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x133e604be)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x115623444)) (leaf 0x1d636c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0x14685c)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f821) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x133836)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15787e)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1428d4)) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4d81b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x124e42274)) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x14b8e6)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 22 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xf55e3258)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1656c3298)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12a64d276)) (leaf 0x1e636c698c3)) (.fork (leaf 0x11e23445883) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1348b8)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x63e)) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x145e84286)) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d897) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x102dfe3fa)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1528f4)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x137e6827e)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11ae2e26e)) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1ba36c668cb))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x148860)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc53827) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(finish h)⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xfc5f13e0)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x14f8ee)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x132e5e27c)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16224447889) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x114621440)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14ce9228a)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4e821) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x10a60d264)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15687c)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x13de74282)) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x122e3e272)) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc3585b) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2b4558a5) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf95eb25a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1696cb29a)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13d84a)) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x111e1c268)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xbe16c2b853))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x148e8a512)) (leaf 0x1101e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x106e06262)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1548f8)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13ae6e280)) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11ee36270)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x106a0b) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a6ad292)) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762b45588b) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 52 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 31 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 48 5 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xffdf83ee)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x173ee02a0)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x134e624c2)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11762726c)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021c428831) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15069928c)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10ce12422)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x18ff1862e)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x14267d284)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x126645274)) (leaf 0x1b635469893)) (.fork (leaf 0x14624c41803) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x161ebc296)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 22 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12c828)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1626bd578)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13b8c6)) (leaf 0x1b635c698c3)) (.fork (leaf 0x13224444809) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x10de14266)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x2b7)) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1308b0)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x176ee62a2)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13666527e)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11862926c)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61cc31833) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1478de)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(start h 3 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xfadee25c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14e8ec)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12fe5827a)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1358ba)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x149e8c516)) (leaf 0x1de3ac6586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x108e0a264)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15587a)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13b66f4dc)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x139842)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x14a864)) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1d62b45588b) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x12d8aa)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x165ec4586)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x110619430)) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x146685508)) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1318b2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x153876)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1386694d0)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11c63126e)) (leaf 0x1de37c678c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1ba36c6a8d3))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x156ea6290)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d22a453889) (leaf 0xe75c738c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xfe5f525e)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1706d929e)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x133e6027c)) (leaf 0x1c23746d89d)) (.fork (leaf 0x16224446889) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11562326a)) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1ba36c4e89b))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14d693524)) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f821) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10ae0e41a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x188f0a2ac)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13f677282)) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a8c4)) (leaf 0x1e234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14b866)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f4588ad) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 28 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xf4de2258)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x164ec2582)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x129e4c276)) (leaf 0x1e635c69893)) (.fork (leaf 0x1922a444809) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x134838)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x2bf)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x145683504)) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x102dfe260)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x152874)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1376674cc)) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11a62d26e)) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1546a128e)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xe65c5388))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 19 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 51 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(start h 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 23 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xfbdf03de)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14f86e)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e8cc)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x12223c46889) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11462126a)) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x14c691520)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844f89d) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x109e0c416)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x185703604)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1418d2)) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12263d272)) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x15e6b5294)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c4568ab) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 44 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf8dea25a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x168eca592)) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12de54278)) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x11161b434)) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x148e8a288)) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x106605262)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x154878)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a66d4d8)) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11e635270)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x159eac292)) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 52 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 43 5 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 31 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 48 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xff5f73ec)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1736df2a0)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x134e6227c)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116e2626c)) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x14fe9828c)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10ce12266)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x18c7112ae)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x141e7c4f6)) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x125e44274)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1616bb574)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 22 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 50 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xf3de0258)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14c8e8)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x128e4a276)) (leaf 0x1b635c69893)) (.fork (leaf 0x19224444809) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x10e615266)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x2bb)) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x144e82286)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1025fd260)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1776e72a2)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x136e664ca)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x13783e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15369f28e)) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 26 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(start h 5 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 56 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xfb5ef3dc)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x16c6d129c)) (leaf 0x2023e470881))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x130e5a27a)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e23c4580f) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x113e2026a)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x14be9028a)) (leaf 0x1d632c5586b)) (.fork (leaf 0x14227c4e891) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10960b414)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x184f022aa)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13be704de)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x12163b272)) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15deb4294)) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 53 6 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 44 4 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 49 5 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xf7de825a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1686c929a)) (leaf 0x3ec3f87c0f71cc3585b076))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12ce52278)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19a2b44688b) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x110e1a432)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xf61ac2d84b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1448d8)) (leaf 0x1d239464869)) (.fork (leaf 0x1be2fc4f897) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x105e04262)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17def42a6)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1408d0)) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1388c0)) (leaf 0x1de33c4784f)) (.fork (leaf 0xee19c2b837) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x157ea8290)) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1d22c454889) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 52 5 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 47 7 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xfedf63ea)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1508f0)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16228448889) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x13683c)) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1be36c4f89b))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x1468dc)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16629451883) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1338b6)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1578fe)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14167b284)) (leaf 0x1de39c63867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x125643274)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x12622c41803) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x160eba296)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 22 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 50 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xf5de4258)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1656c3584)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13c848)) (leaf 0x1e636c69893)) (.fork (leaf 0x13623445883) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10fe18268)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x145e84506)) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f897) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1035ff3fc)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17a6ed2a4)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x137e684ce)) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11b62f26e)) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc33857) (leaf 0x1be36c678cb))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1488e0)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0xe6dc638a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 23 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 57 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 30 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xfcdf225c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x16f6d729e)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224447889) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x114e2226a)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14ce92522)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4c821) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10a60d418)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1568fc)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x13e675282)) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12363f272)) (leaf 0x1c234467891)) (.fork (leaf 0xf61cc2d83b) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x15eeb6294)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2ac5288d) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 21 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 54 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12e82c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1696cb594)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x13d8ca)) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x111e1c436)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x14968b288)) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x107607262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1816fb2a8)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13ae6e4da)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f637270)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e434859) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x15aeae292)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec568ab) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 52 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 48 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1005f93f0)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x151872)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x13f84e)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x11762744c)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1da3ac568ab))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x150e9a28c)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10d613266)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2b3)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x14267d4f8)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x126e46274)) (leaf 0x1e6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xb215422815) (leaf 0x161ebc576)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 22 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(start h 1 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18043274c2b8d0a0b12614c5810c81309e31e8683029d3096303847f0c453086610863698470d6419f4c2196462c841fa4c1f8c720acc5f64b5d94b62d7452e4c1d8a720d7c2a78c18983710b42158b40983312d42944c118a16304260bc6090c9d305621484271681304e1ef85ac982314245a04c0f81ea18e2606c35f1817152c2944b8f971e1902604c1050c79301e31e83df08ad30160a7863c9807143c2148363067d300613d869104f92ffe2868b4097fb074c31f4bfb8846190a5fcc19d032e2cfa5fbc63901820ab45c54bd9834e2f625facb4b08360ef41dc4bf38bfe17aa5f8cb4b077a0f6c1dc4bef8446087c5a14bed81de18e25f5cb610baa181c3114be988d611bc3274be789ba1b2c26f4be58bde190a5f1c63500aa054c0494be189ce13945a24bdf870e18d25eec53d0a8a193a5edc38b0c692f660d08b3e97af02840518b4297ab07d40f88b3e97a707640ef8b4297a329f45464b8d971a23ba5e7cb8d11d92f365c688ea97972e344744bc9971a239a5bacb75101d2f1e5ba880c978b2dd44054bc396ea20225e0cb75100d2dce5b98800977f2dcc3ff4bbd96e61ff25ddcb730ff52ee65b987f896cb2d943f24bb796ca1f8a5dacb650fc12ece5b287de97632d943ee4baf970a1f525d6cb710efd2eae5b8877c97532dc43bd4ba796e21de25d2cb7d0eb92dde5bb874c97472ddc3a54b7996f21cfa5b6cb790e792c163978b0516da1c825d0cb050e392e7e31680b4973b149c367852a973714142a1852497330dcc22c4b9783fa2cfa5cac63f05562e4e0c281ca972324044818b8f894e061c31f4b8d91c62d344724b8b81d618e25c4c5cf0c7200fc31f4ab183822ac40e44b078c6e0ff435483fa96d31d5402b875696c70d54030863a96cb1f645a587da96e71fd43fb8b6f8c72030c062863b079a19025b5c81110262d9e070863896eb200c5a9880497071f143e187990cee1e6a5c3c09b0f5d2e165c287bf0f5e2dec5c28b7f16e21efc5c3876f0efe1e445c28b7116fa1efc5c387c10f4e1ea43cc879b0f1a1df45c1876c96f71e0c33a8784970f1ebc3b2866f0ecd2e165c28b8716e21e045bf877316f61d8c5bb875316ea2d9c5b58b6f16e62d945b18a8b15121b8a5b1cb630de12d965b286fe96e72dcc3844b6f96de1c5a5b5cb6b0e4d2d9e5b3873696eb2dd43a24b8796e22dfc5be8b7716f21e543cb87850efe1dbc3b887670ebe1d3439f8b8716da2da438f87210e361c3c583870c970f1cbc1c9872a970b2dc45bf8b7d0f561eb43cc879b17021e443bf877117071d743aa86690ead2e063cd87990f0619cc3c24b05960a1c2c5a3870c960b2da43874b718eea2d443bb4b7f96fa2dec3b04b7d96fa2dfc5b88b6d16d21cc4399872b0e3e1c8438d870f160a1c325bfcb790e812df65bb874e96f72dec5bc8b750e852dee5bb875096f31ce45a7873a96ef1d1c5a4874896eb2d9c5b8873496cf2dac5b3872496d72dbc5b5871496df2dcc5b7870696e72dcc5ba8a89150e1b825bacb630ddd2dce5b286fc96e32d9c5b6872296cf2dac5b3871296d72dbc5b5870496df2dbc5b88a87150a1b7a5b8cb630dd92dbe5b286fa96db2d9c5b4871096cf2dac5b3870296d72dac5b68a8515061b725b6cb630dd52dae5b286f896d32d9c3808b6916d62a0453f86d896d72d8c3734b6996ca1bd25b3cb6716d22a0c54086da96d32d8c3744b678dee2d9631886f296c718b43724b6180121a9c0054b5f80121a940054b5d80121a8c0054b5b80121a840054b5980121a7c0054b5780121a2c0054b55800a197c0034b53800a19740034b51800a196c0034b4f800a19640034b4d8002195c0014b4b800219540014b498002194c0014b47800219440014b458c6618bc3254b438c6218b43244b418c5e18cc3234b3f8c5a18c43224b3d801618ac0044b3b801618a40044b398016189c0044b37801618940044b358c42002a599c61b00152cc62ee800a965f176c0054b2d8956001a595c4a9000d2ca62458002964f12240054b25890e002a591c3d7000d2c861ea8006963f0f4c0034b1d876e000a58dc357000d2c6619e8002962f0ce40034b15866e001a589c335000d2c461998006961f0cc40034b0d865e001a585c32d000d2c261958006960f0c3c0014b05861a000a581c00706160012580c0070612001257fc007060e001257ec007060a001257dc0070606001257cc0030602000257bc00305fe000257ac00305fa0002579c00305f60002578c00305f20002577c00305ee0002576c2df00112bae15e800895d309840044ae784be0022572c19300092b8e0c8800495c3063c0024adf831a001256ec18b00092b6e0b7800095b305b40004ad782d6000256ac16900112b4e06a800495a3034c0024acf81a20012566c0cf00092b2e06680049593032c0024ac781920012562c0c700092b0e0598000958302c40004abf80d6001255ec06900092aee0338004957301940024ab780c6001255ac04d00092ace0258004956301240024aaf808e0012556c04500092aae02180049553009c0004aa7804a0002552c02300012a8e0028021000d2a86002801f000d2a7e002801d000d2a76002801b000d2a6e0028019000d2a660028017000d2a5e000801500052a56000801300052a4e000801100052a46000800f00052a3e000800d0005) (ReplayFast.packedGroup 6 0x2f1466888d0978b32f446f4bcd979a2f1466888ce978b32f446e4bcb97962f1466888cc978b32f446d4bc397862f145da87ef17792f0e5b58818995732ac5e18bbb17661fb2655cb6b102d2e9e5d38cab16d22e8c5b68ba1197d359618f80310c6932665b88c7516820c9464c4d63969a12ec250848c9ac3332431e4c25968e3262621cb4b1885308e5a48c2296c32d846124d5f820a18f26aec6430bf617aa6adc2170d2208626acc2af16c2094c17382f4956f2adc55e82149aaf086c33682149aab149c35b852c96bf08ec5af82a705c20bca6a9c6430d0e0b126a8c4530c79353e5a8806c9a9b09d43204d4b887a18ea6a4c3ff0c6d351e5a6848c96b72d6c2ef4d458b0a19026a1c57f0c8135062be86409a7f160c3204d3d89b218fa69dc0930c6934e61c186349a6f0e1431a4d3588aa18f2699c4510c792fae2a48bea9a632d340b84d2f969e0cea5accb590aa92f9e5f3863e9a5b138431f4d2b89be18fa694c4db0c7d349e04786349a4b024431a4d23812a18d2690cb470051347e07886389a3b2d540ca4d1b84ee190268cc27f0c81345e13e86409a2b09ec3204d1396a6035a688c0ed0c71343e5b78633079d34365a583b89a1704d431d4d09839a18fa683c3fb0c6d34161fa86369a070ff431b4d0187ee18da67fcb5f0c3d33f60ea863e99f7072c31f4cf98bde190a67bc5e90c8533d622b863c99e717c43214cf18bda190a677c5eb0c8533ae5a4833e99db114c31e4b7b889e18f2661cb6105e9337614082870c992ed65da8cdd0f9a1f3c3e287c31706330c66e87cd0f860eb43e24cc38c6a02a43d787b30f3e330c5bbc78306ee1e1266eccdd16ee1ebc5bd8b770f5e33b466e8ceb19861e843c38ba719562da45d18b6d197e2e8438c86630e3533b65bb87af19ba18d43cd879f19d6330a5bdc7990f3e2dec6614ceb8f0601d43c24ce98c7a118c62f4ce78c8618342118c8c99cb190416b864101823222671c63901b602f45c54ce18a4a1b342954cbf997e1cb25bbcb770f6d32ce6598a5099bf32cc5274cdd96ee1ee25b4cb690eb132ae655876899b728ac2e88a2c99b325540f0895699af222c222888c99ab265428a899699a7222c223888c99a323245bf88c6999f226444d888b111a21fc3448876999b25542748956999718443058641030209fa664c373089d331e0e48661038933162de8c9e975f079c11b820a970f03cc31c4b818c6a025c330809296e30f6c1f18b4096ff120431e815f090a18ea5bec353073130ae6158642970b074431f4bab87ca0f9c5a04c89856a32225d6cb4706212d961e2863695b32b0c56c8b3e96e713f427c8b4096eb088410e864c960b14a43698524998333045828b7516e62edc3f98b65175a2eac5c28b7d16fe2dc43ea87c30fae1e0c5c08b870f0a1e0c3e287c30eaa1d5c046837d0c692e1e3ae8771170e1e143e2838d0ecd2e1e3bf876d0efa1e4c3d38b870f752eae5d5878d175e2e0c3d14bad975e2e0c5d687a70f7a2e143eb4b0596d62072660c81f105d2de65b5881a976f2edc5bc8b770f7a33045d687a896f31f4c5bb87b70f5e1f443e286790f852dde66087a50f462e04661cba90f1133065d48bab0f1d2ea65d48cc119862ddc5bc8cbf1609330e5b4875a998332ac3b54cbf997e1ca4194872a997f18fc31c872b00821ca265ec8d516ae235a65dc90f16aa244265cc91d0992247a65bc9c1185e270a65ac6371442171c5114cb3949a32145254ba594da2d7c5374cb194ea2d8453b4bad97561e4c5d68cab16fe1dba5d5cbab19622da45d24cb199561db25b5c81116d618f41f488129723240c5c8864103122402657cbff168212ec2924cad8c8630545ff85e899571d945b187669953253c4b0896312aa255c4a48699127d329e0f481730415329632185ef0be2143460a4ac78c7203ac56380ee99472d145a88b429943190c2fd84130bdd31fe32184fb18fd326e2758c9a993f16b436885aa993b0d1c2174c9b89de2d1264cc35b062a0c4264bc35906b62d0264aca05050a281a649c5630d921592648c1e503c62d0a647c05b1685323632185e90daa17ba5cbc1f9172d322e321860b0bd132260c28274990f0fe431b4b6796ce0f8431e4c858bfa0b243214b1b873a2c6c641c3a7168932060838109167d31fe2fc85f098fb119c31b4c7b854a0a9c3264c79871218d263bcbd7168600bc04c4c75897a130c5a04c7380ee01ec59f4c7184de09b459f4c6f8c7e30bc0ea4b1b873a2c6c1cc4c6d82722d0a635c46308ce18d41218055012131a60a9815908a1319e502858d140d319613f867d04f1318e29f85490c9d318620284090c9d2b7631c863f18660acc60f81cb01d62b745638b4297ff143c5ff4c5f8c7a0f64215845098bb12c45a04c598a1a316262dca5305b6295262cc4b10a4d315e1b1850f0a4d315631e847b08461152629c46308a1314633d80f0989f073c31f4c4d908e215a625c88b02762232624c6ad07452c7658c8b1d1681305e3028c1698070d046014c478c72303c33e8bec988b0f64621c3bf0771310651a8b5b146d30d629c8c34987f26541128996987b2814503858f0b222d12604c463181130ee4b98980987327345ac89ce9863295c6184c37887e18ea61ac4ad181930ce31f82b3039d2d765ae8a6098632d7452f4c2f8aa6096c31f4c2d8c0e)) (q (ReplayFast.packedGroup 6 0x18fc66c89609d1333644ae4e7f96ba35d46188e7e9d0f170470f4e858b1a0a3c3204e8385660aec25a8cb18b7616ba660c46300aa18d273ece1b103e39f46604e1b8fce2d943f44cdb99b6190470d8638974f18dc5d38d6519613a064db8245136939fe5358bd09cfb2f0c6bd4e7b86da0d3c6754e798c8618345f24e778c82061473ac2ab1a99322664486409ce716642cb8b449ce30904123864c9cdf037c07085aa9cdb09241194e6b848a08e46aa4e69985e151c10d4e67856e0ab42d74e6582fa087c6ab4e638f8a02a43e14e61807a152c31f4e5f847208ca72ec36d06e22d0258acb4107962fc2585cb0b162a0e6a678c6430c1e33c272dc60f05b2086a72cc3a90756193a58dcb4506462c6a72bc3a5069a0e7a72ac02b006a3482729c34f1845394631e80df02c2309a727c1811a6139366a68d1702fa2b445a14e4b908204044214e49911611244464e4790622f2a655c979170726244cd4bb5976a2e0c6554e45834a067c7164e4392ba390649989489c7f21042018842955f34ec6928ab7155e2d0a71eca050b32281a71dcd3b155e349271cc9e713f138de43088689c6b05846024e2b96e238aa719c88b08962232718c2b70c7138be08b8119167d38b60878111167d38ae1dd8d0c9c4b38943204e298f8a1f0c05580ad1685389e6868b409c4b060c6324e23931a267a584c8f102ee23ca587cb0f16120e6a588cd011622340a710c5b70b7e193a70fcb710b5538764fe8a0c9c3728ac15b8a2c9c33368c65b8b5d1aea2de46188bbe9c2f110c5a24e1582c61932709c86910fd38461d186b10739383e08986429c1b0d446754e0b89e613c43274e098c6a0e941a38bde9c0f04bc0988b8a9c0b01e403e8b3e9c07172c2d985ae9c030b3c16c8cf69bff190c1698c2a9bfb17e408586429bf72dec35e8d349bf3123c24e8d469bef094403982329beb0f741ec8b409be70c5c5d64df187b2310a596c565165a157a6f7c4931a8d37b622f8deb87be11626f4c2d305b633da6f3c0f701fa2fba6f2c5890b162d126f1c0df0c6e2d9c6294de18bf633ba6efcb7f02ba34d26eec66b0411314631c8c5117d9376e1638c8519dd37661ef85bd0b61375e0d1807d1b85375623b845b1aa1374e0b98d309ba3042c3214dcf88f618ea6e6cb7f02ba2dea6e5c26b04d22cfa6e4c08704a208ca6e3c4cb099a157a632cc650c8133161ef8cc49b8b190c2fc8cee9b8700b40718d209b83131c2924dbf987e267a6dec635015636ee0288d3a9b7327944fd4db793ca27da5b4c9db13722da26dac999134d36ce4bb898a9b6325dc4c34daf92b225b26d6ccb9128936ae4978944997724bc4a54cbd997a32ea6d4c891114d369e44888ac9807359c43d4d6990ca21ea6b8c86511012ec65d8885696d72dac41d4bc9904a20ea5e2cb6b10692f2e412883499a32e44668895a972332e45c88946997332e45e58bc5179223e265cccb912612f2e6b78bcb1ae222fa6b7cd6d1ade22a26b6cd6b1ada224a6b5cd671ad621f26b3cd671ad2219a6b3cbb11ace21625d8cbb9176221225dccb6b177220da5b5cbc116d6209a651c1e509da13d40f18ca296932d241a48c02988b2d2c2158c449b4b187430c4d778c3a1762659c61d0b392e9630e840c996b18741e84ba985ba02da5dacbb5175132ae5da87b3195632d43e54bc1976a2f045d287b49ae735cc6594c41988235da6d1cd731aed36865008a129b3f280c5084d9d940228426cdc9e113e136664f089ee9b2f26c45b64d959326268a6c9c991134536464c989a09b1f26444d04d8d92e6260a6c5c95112c936264a989649b0f254c4b34d85976624ea5c6c8b31719360e45a8b8c9b03222444e4d7f910e22726bec889113d2ede42f8870998333044284ba98f662f025dacbb517521e2a5dac7870f412f465328bd0977f298c5e84bc794ca29a25bcca6314d135ee6bd883c998335ec660883e97872f0c4144d7b9af62de45e38bbf176a2edc3f84d7b978620b26bccbc310552f465338bd096bb29645ae4cb3949232ca6bbca471965337e5228cde9aeb290c66f4c41943e31026b9ca1d188132fe50d8cbe996f286465f4ba1942e2e825b6c9bf16d92e8e4de8ba2987326ec61c8cb7138d30e661c89d299a3250c5c8ccb912592ece47f8bb2977723f45dd4bbd91f62ef265dc8f7178932e65e48cb9197623d45c88904997732ec4894cb9997224825c6c8c517192f3e4618bce979b23045e64cbd917a2f2a5e4cd71179232f445d8cd1119532f665e88d89ae322946b7c88f1adb21e46b5c8631ad321546b3c845176320cc5dccb6b10452f063e48caa96d732d45b58bc117721fac3e38bb096d72dac40a4cb58f622e963c3879c974f1c6c5d34cb18e322e9a5e8cbd119622e945394cb1996229ea5e8cbd1196a2e945384cb5996229e2620cc41146632d45144c41988228f265fccbf146232d45134cbf988228ea5d0cba1145e32d45124ba1988228e25b6cb6d196e272a5b6cc3913ad2e8e5d18cb713912e8e61c89d496d32da465b89c496d330e44e84bb397662da45c8890c96d332ec48d4bb3997224a25ddcbbb17662e444854bb3997624625ddccb9124d2ef65de8bbb172224225ddccbb122d2ef665c8924978b2f145de8b91120d2ef665d8914978b32e44914b8d971a2f1466888d2978b32f44704bcf979e) (ReplayFast.packedGroup 6 0x7bc4b44f6f9ede38c431f85cf0c813e6e64285f9040d3e661d783b116893e5e64282bf19f13e56340812a9f2708cc11f82350c992b865728ae104113e462b086c70ac93e3e1b5836f16813e362d786bf0b513c265b98f089f17183420985fb0be53e262488b731a8d3e1e1bb8bff0a4937ae23d835d1bd53e161ae84589f0707bc617869d1e353e065c48b8a984b2bcc6124e9b864e0c9467d4ee98bf2379474f8ee907823a6a7bfc26504ce3d3a7beca09197d3dee27d8d7c9ca318f40438e509ef303e407f8bee9eef14142a38524984b2dc46124f75841219ac1054b95985e2e527b9c4c5098e30526bec5f91779387e2de8e1e9b0336046be888b111a220c43b868910e92ece2fd855e9b37131c2d54b9795262a5c5cb817f049a08425dec64319de1b146794ec180fe0dd46994b6d96da3b026cccb6d1b312f365e68bbc9af735ec4274ec19d82366a584cec113d930e661c899913552eee5dd8b09176624f27b8cbbb12713b0e5dd8936987330e47614ba3935e2e8a7a7c0891e9d3dbe15d863895bb18dc0ac84730c69393672686409dd73bac56e4f6d95f231d40bb8d469ed7190c08a8ed69ed309346178f629de332147784ea782c23a9a6eacdd50c793d9e32185f90bd5370e0d38dc29eaf06ac7ab4b1595f22c5278ac2691e293b2e0d082651d9538362838e0c9e1b14346f74c95940a281c64a8f0c9d6b3ad431c4dfb9bf618f27b2c1770c5e12625e4ce1b17912f8e31a80a117c53d8e29a835f0a5536ee6dd86349ec3131c2628b409ebf182c6794f5d84ca099c59f4f5b883233ba7acc5f90c853d5e1328e4e9eab26b45d14f53807a3482691c635005a348a7a8c5f919e53d3e0458b3e9e9b0c746b281c09e9701fc04c4f4984aa08ca58acaf515e2104458a4f478102020c59f4e819d0236627a2c92b12653b2676486389e87131c2628f329e83173c6ec4f3f93363cf676189a918713cee2318f2a9e73164c5034c61908231844214f379082040c4214c798c6a2f7c3548c789e6b11ec22c4f338842107c5a04f3196462d12797caa1153e38a475286349d3b3a7465b4f2d897e152c2924c7d8c7a31f4795cced0d8634ca794c4bf1e352da64aa869912ad36d66da8b6898bb12dc62e4f018c72037c7804f278a960e62792c3e50b51398e73183690f0a2ed43d78ea500e21e645e04e638c6a1e6c1bb87851cc53c8e1e185bd0abd3c865718b429e3f18ec43a8cd71e3b21fc44a4e998c6e0c7474c4e8b8c6a1e6c7314ca999523a2a78dc52d0d66149278cc4c51a8d31b609b8c6c9e2f140c2838b4099a7222c4468cd3089a193a78ac1f702e6065c7274f138c7a2d0460d837916f5337605280a719ba2f5a667c89b199e21d443f4b958c7e066c5ca4f118236047467b4b858c7e2e143478c4e9e1f2cfc6398d209c9339247198b449e1b0a2c3264f0b89f63c2629a85269e0f091429c8d789e0b071434681c29e073b044f54f0185662e2a77fc17516853bc62fc8ef09dfb1a341034efb8c820ab46a64ef98c820ab468b4ef7851a16343204ef586f60de45a04ef3842e1a3c10a4ef1848601541034eef8c7a37d46294eed84b218fa770c6391dc23bae31f863900720acc6278ab5183d3ba62fc8ee49dcf39cc5a78b429dcb158435c85669dc7108c30685f29a3f18e468f8665170d3b8601f8adc9bdf12c46f74dc18a4a37042628c1a9dbf17042d84ea78c7a2dfc0b28ea71bf53b7602982069db724fc31f895d12be33344958daa9db30b4416d8cf89c1b0db47064ed78c1a33da76ac1e700fe093472f4ca784b2017c1084ddd83d205cc6ee8ca699070e946414ed38c8618346524ed1873a1abc1d04ecf8a7214a2766c0a5014e1932765c1e90306374a680c637078616f46804e19897e3862764c041065218fa763c6430c1a17a2731cbb51782398c3d74cb9864a37ca6bcc1bf0d2a071a6cbc2010d36080a70cc54b06e6149266dccdb1c3135ce66d8d729d033a046cb4b6993b23a045b44ba199b62e8261cce811871386e70d8d78997b2c2465e4ba79c362c245d38cb912952ef65848bbc9adb386c5d38d6d11592eee5848bba9b0b2c246c24bc39c362f0a5b5cba71c362daa6bdce1b1af52e4670d8b09174e2e426d6cba71c362c246d64c039c362e9c6014d6b9c362e9c6b54cd1974e386c5848cd112d92f165d38e1b178935be70d8ba71add3b165d38e1b1ada229a5d8ce1b174e2ec25dcce1b174e2ee25e0ce1b174e2f025dace1b174e2ed26b3ce1b174e359c4404bb79cfa2eda6d1ccdb1b45310666d8c40997f336c65f4cb799b632da6cdc9d91b3536664ec8d9897473a045d14b6d9d0226cc5b64ec393b22772760c9d913bd3afe1b0836516813af61b6850f0a493aee06c80dd167d3ae66258898971f06245c74eb789fe14045a04d498c6e352435c8c869d6b344433f8c0e9947255465189569d6718d411e8eb1805a3492757c88b028a2232756c1df005e071a755c19f034a2cfa754c6430846183c67b4ea7884618ea752c7c5075a1f0a655c975187e32aa751c63b05ae03046854ea18c7a108c31e8c5508f61af42274e9f9bca159274eca0d141e319c4fa89f89d37125c5a24e9988da340274bca051ce6281a74acba71c3620c45d84e9383b607743264e9197a605ec67e4e8f86420c4c5d64e8d8c7205740608b869d17))) (q (q (ReplayFast.packedGroup 6 0x2efa832c1991e91418e5da8bca9c3b258480e4db3931e36cc70e506193c636da668ccd1167d413e43088691ae2413a82fc98f133d36365c78c64977721846b58da920263b127c4c4b115f23e226f5c4631bd53c265778f089b07360c5dd4b8d971a2eea6c2cd831b092f1e5c68d8496bb2d745e34b7996ba2de280cd0191b1932f680c897ea03b40644be4d7b9af640725e7c8b1179d406e426901a9edb0b64320861505b618ea7ebc1991fad3326664863c9dbf173c76f5007a00e1902612caef18492e562a58b949ef73dec3214af795ee3db25efcbdf0c69300660086409e3f107c1e58df0973f2d945cf5057a0ae3c7a70ec99f133638725aac7c50f862d547144ec59d8a32f282ec4bf0b512f362168f609f6b22546d35057a0ae3ed26b6cd6d1799405631f84a520293ca62a18f28a0b731346b84b8397062e8a80fc95f203d415e82b8894956b2ad410d4c5b830a316a822c7c50f8641147144f0995ea3c2282cc7c50f860ecc1da8c2ca0af335c43b4b5596aa3e62664c47b1991415658489fc99b724ac31f894119b240c27dbc95512ae3edc66d4edb86463b425b4d01f16d23b6a829c949208d414623d837500fe2dea827cf1f18962252615c643059e30aa826c8af179d412e5028fbb140d312672b8c8318912ad67e18ab51e414126425901a9afb35f4321504792ba407a822cb531f313c261b18f089a3b076468e4e318d02342a618cc4d10d5337e6268d68991f2fbc6474ba19742337c6184fed9fda38c2821c935129141066b48da8a07f257480f89789d133a2480f503d8c7e05e40ec8bfca01f3ff45aa8e489e3f21ac43a8f1f10fe403a81dc9891e7d323e10d821702f2323a81cc8ab179934c60bf8d3098b73f0c5e94e439c86407a6b7cd6f197938766cc8ba31b3a3c0c70e8c5aa06f28147398a069b8700ec0378dc2a06b3e3c5a09033864a2eb276fc3df1dbd34860168d209b5b36b466c8e30a06336ac718502f80fe0ddc796502d896a16c280acc7520293dae08981051ed618ea785cf611e15326664c8b409dbf12bc76f4deb884637aa64ccb47193134a624f84ed1a5140ae31e83df1a6540a67fc811b1a65390e4a0863f1256336472150239e06408a73fccbf1cfd409e0458e2ca04b041431e4e89928218fc49a89491d112c6e7648c0e9caf395c58d4c6398c614ba811c9fd13ce3df650689f91efa39fa729c3451ca5408623186369ffb222c7fe888c985707ec6154ba796a22d12668c02b19a136be6d68e3099b713b45a24e9582b630126bacd7518612dde27b85471ec53fee7fd8b771d29316e62d8cda9c6338c46d74f9d9ff62ddc7ce8ba69adb2ddc7fd8d6c9b1b38c46c64c3b9c6230ea5b5cb7716d536b65bb8ffb1b59300e5bb8ffb180535ae5bb8ffb1ad52f165bb8bc49adf2ddc7fd8d6e9d8b2ddc7fd8ec497632ddc7fd8bb097732ddc5dc4bb596ee2ed2626cffb1899359e7fd8b771acd2ede7fd8bb69cfb3fec73e885f10e52d7662d8b5c9863316c618501f9c6225ba80ecffb10b9406e7fd885aa03338c44b8501798920e7a80ac63f0aa20c9469e4cd18066348270bc4411c2d2e467fd8e3116ee2e446d78f7919a139fe62d8c411cfd404e62588749ce73eec5a88e72a023321402a8d96a01f225c4308d68a01b16f41ef85aaa0173eec68d50098c8613ec6e2500785ae3eb2802c54b097e14a26d3cda717993d6e32185fb1eb5400e2de85aca00307bc27d8208956716ec2d54ded88f6103c6f64abd957a2acc7904fff84ae330a7bcc93f16d2250262dcc5b1ef21904529861514a9316e62d863a9ef3294c16c8a54999f22146674de79bce3de45ba4bdf97be1aac5ed4ffd828a05045a14ffb9ff2214a75cc63b10ee220c75c4ff9822a18f4212810d0c753fde4aa81e112ad3fd616a8cc29fe73c0c4fe4ff1897613045a04fef9aca07027f6cdab1b5336a465e4d659aca18da7f5cdb11b693fa62c48ee49fcf0864338821a9e3b218462588691e393f963e287c3076a0ecc3274fe38c7e096401f8fe299db0d9c6764f1796823c5c6a34fe38c7e0acc0cd8cfa9d1718fc15981ad19f52f065bb8bc11d153ed6435887f1f693f862a584e29fbf3b0c4a64fdd896612e45a04fdb882a105c5a04bc19d4a2f02676c46319d93f661a985129faf3d3c1268fbe9fab088c02c8d5a9923255464889569fa72f3444a88aa9ccb07ac7324fcf9f9e33da7e8ccab1e7939965f78e65042e01645a14bcd9f3a2f3265ecf9d19792f3e7ce8bce9b073e746c14b8d9f3a2e325c8cf9d172136b67ce8dac99a33e746684fcf8d8233ca72cc5f51cb13f365a18bef02ea08227e5c245097e303412186349f93173c2d74fc7886a10e41cf4fc5810a00ec6904efb87962dbc77d86389f87086c55c82109f830b3c16c8cf89f7f08dc0f382329953253c6544bf38c8613ec5f94fbd8c86141467b4e379132333c66b8e369f773bdc7428b429f73210420388429f6f255427a89569f6b312c44a4ee79d0a3b9a798cb111e62340a7d9c45b08ca193a7d8cb5516893b9e77b8ee69f5f2b2468c4e759cea19027d6c64101823bea7d5c41b083a2d027d4c63f056a00fc67d4fa59f4a34327d3c3cb1a193e965b783cb0c72190415a8d4c9f4707bc67b4fa18c72057406f8bf69f3f3dec3214f9d91722b7445b4d7b9af620c441c4e3192d6) (ReplayFast.packedGroup 6 0x1ebc3cc863f19b2250449585e5147e278c77485fb0bee25d44308c61187e312c43690491afe3ae478e881f1b0a2f3c7fd8d8b1d8635a461d894d1b4e363c4b08933203a41ac4c68cab1b7e2e8c6cc8f031b3a27f47be8c391b62336c4188d6ea1eb43d4616906d0c6a31e41d383a5052e3a7c6f283c11dca320c0bb8b2b1e9a2d6c1f88d38a0db16b48368e9e9e233c446388ff919ed3c4626285bd0b5a2dc486b8f110c753f6e31e83df18363f6c58c902b20f218ec31a82c3183642a46e28c8500aa080c7ca8ad71582381287dcf110c7543ce31d807f0c6a022c5b88c2316c62e5c7174b319ba20b0c5984c5b98b618fa583c3a9075617342e48e5921ea30b46794e598bee3962598c5211ba2372c2fb83770a42146c6fe8dd100fe18d463c859f0b420ea41d58ff9020a33dc31d8e7b182e3d8459883bf160d372e7fc8cee98b7316c0c28cfc9ba3374431e81130c8541b61f683ef1a7137461bb83df098e13140a68b191ba218ea58ecf6f0b5937f67fc8dfd163a18f411784c906ee12fc26384c507be18fc58c90790c7618d40838e051e2b05fc6e94dfd963a18f402b822f0a4208a41bb8ac31ff2131c26283df163241e431d8635021638148548ad7190a37f41014e4f97a643b258cc63d1e563ccc23190510c6942a68548642963b2c747a78ac30c722c747a78b4b0a422c642908f6a9633190405f84bf1ec218fc58c8e018c82380464450ed8c7e2ff43338cfc963b08bc1148b1d21da01fc31a83450112022c11785211c9e3dac32050ed897e18fa58ecb1d169a015c2908ad70406321425f90ed04da3fe467750ed898e43b431f8f151ff233ba876d0ed0c812c7658e817320d92c7625f863ea1db16f402b90ed19e633bc58c8b1d16e215942b485ac9c9f393c6e58ff91b89393e2648e4f02ee16f48799080a1f33d3c5a58f60a1ef05cc72750f588e233fa879c5f90226190a73fca09147e39fa878c0551a9a080a7c7cbab16823f747c78df29efb278c7be4c87880e321a55ccabf1572342a7bec9e70c8227cc6338f7ca1df05cc1014e2b878e38aa76ec2cb044e3b7280ac63f0b9e4052876c2c703e6080a851cc51170e00e485150eb8b9e3e32874cb8715562e2a873c0530446081a863c63f056a00fc8638fa8a1cb38147598b3e99c330bc1268ce0a1c7190c2828ea8a17b17e485e50e183de13ec7ba50df848600bc7e650dd878617ec2b250db8b9e12fc7c64d4d990a0b1c67c4c6f8c7e30bc637866717f93ebe7d78d4ca1b30f7c31b4b2196462c8458350d7885239ea86ac643082618345f250d397ee2e1c5558e4c9acf359c81c50d1985e150c10b50cf9d5e392a866ce3b17dd3d8e27d8f629dff09145f78efd0416014c77f4bb387862eca865ce1907ca0f9c5ff50c98a7e14a25f5c47d17d52e2631f8f6f171233ec863c6931a1142068408f609a6305cc5fc8d309ea72cfc5fc8ebb9d763d4a77ecefd040938de4348eb9110a38da767c4b51d9d431654f8a9900b22fbc10b500396ce400a861cadd1ff2051c6994d5783d2060c6ab4c4d844601640508d4e98eb31d481a5057849a06147e14d679782386c41c904910d6359c82b8c4ca183099c1328e04a17f19040c18265200d42f632184fb19dd42ee2de85aaa17318ec05c81371a163fe46ef4ec590ee3b1285bc34b19d542463218bff19dd36ce80e8d911b65392e42088430c72392c8484ed78c86108c76b50b5884633da859c1ef03ce3552809c6430a0a322a6b6c6430c163ef2827cb710b613bd617282eb0c992e765ce852d09763bd2820c8610c7621dc6259040989b2f0470d883920922f2c626904f10c235ac6b690131b4d42c67fc81131bf5408e4958bc11c3620e48248bcb189a413c81c8bbb1266408a830ccbf20c2282a857c6430bf233ba83cc46320f1378e1b38de2a10b2dfc8424ded86e637b25afc2cd16bd42b623d84231f0942ae7fc81051ddd42a660d8cee9b9f373c7fc9008a143076485050a79876363a84fcde3213e37ea6e7c3731b9d42961df855ea04741ac66d89791b6226244cd8ba31872408a851c0b91685373e0898dce961f2c3c7394e1582b63852850c17919f9427e5bf8b8aa13b05946714f9595ba3e5263dce9318f60722798cf310ac9426e7b08dd8a1330e8435a839a9d7f118c75f4f8588c63e1284bc1650c75425632080c11df1424e83e8b3f007a2fda75fcebf1a65424607d8b42a11f2dfc0ae8d50a11b00e4627508b8b7a157a7a8cf510c852b36566812a9aa3118c1ae8d50a11316dc2d85087827a3a4a83ec0e320f9347e5648ad11a3d42165b78b8a9617207c7234f399e722812587cb0f1616341a689c0f71a253a3e7478b409e8312fc7a0508395ba118c6924fdb88be3f6c6994dcf9ff2042c6e78dfa9c8f2f24723901aa1030efc2af4b7d88f62df283fc03903be2e1283ec0db167d41ee1b9900499eb34cc35a8cf4a0f30d9c6995077912a2f3a614c443193935166a286bb185134de31a831b074e34da69fc641079634fa83ac6430846183467c507392c24062837cda919ae2eea601cbbb180641ba838cccd125541be66b8da896f7148c5bd506d835234c2835c63f128233648294bd19c922d3c7fe4c37869a30da5aecb5d17a141a64cd8ba297bf320c5ef4f4980e63d22833cf7112992efe4ce8ba29bdf37bc5a04b7996f2)) (q (ReplayFast.packedGroup 6 0x32148738ed719ee3db431c8bd906e641e401a8aa7154a2d0c31b8c6b213218f46358c5ea13342e45b181e7046e18e40718b4706e63b2401a803d154e2a9401d839921322d0c31f8b7f16a602e46858c23041a3efc17082e71bce2e1c7b782931e0a070469481ff19063e6469150798c7218f46eb86350c6e0f7c83c4c238bf2321477e8ef100ae18d46118c8316823fc46fc4da78c7a0dcc6d38f7d0c7a37347de8ff90c7a042c7b38c3f12ea319c70086391b4e32045d18b0b10de2d1c084907d130a269473e8c4b06e622844958cd9056600f470388771afe2f1c75c904d1d86362461d8d8f13c63a046b789f31b3a3d6c5ff850d0a1e18f47fc8bab1ac242146f886369eb727cc4f18c3f12ea269451f88a10c7a24ac7ad8f1d18c1373631f8f410c6d3df63208f7d0c721904640810920fa3fe431c863d06e614342878bab1a6637345fb8aa7154a31ac31b4f7d9ade3cb431f4ca796163c7465388769fc73804585886f1d72329e75086369adf0424083863d06e63fe48498b7f1bf618da7d6cff90c7a3d9c7ad81ef0a1e14347d64ba3976a2f043d78dc30f31369e7de8985134a380473e8639021628fc625863d06e622847fc892b169a42fc6338f6712ea30fc76581e902e627cc6d3850f1f5a21844368d81178e2e8c43b8883113241347618d6f19b205fc6c489e31876363c7408d9d194e278c4f98c3f12ea18e449589411fc625343d78961176a4074585898d1e3a267c81c8f5512663c0c83589fd19563cf47be4d6f8c7a18e485f8ca70c7d2e8e75086369f5b3fe409481270406090c31a8eef0c6d329e7a086369b4f3ef47fc863d021618e485f8f6718ce380473e8a3f18960dcc450892b1eb637a476b886110ee21b46bf8883178e22648268ec31b4e3b2c4f981e9187e25d44c289a5125633640bf8ca71b121ebc4f18c3b176a363c5858e811e3a36746304da79e5a18fa630d039126632a480e8f2d131a41ac4cf8cab1eaa3cf478189fd1ef93d9e27d8f669f7b18e4085863d06e63fe47de8d6d1eee3db43208c611b4e06041328fac9b4f18e408481071ff2424c2d38dcc98c318f41b98f77097e18fa869c6390c82030415690bf00b641f48694ee9824604946cb4c5d9cba31742944ee19dc218fa58dc0a5015e2b5458d90989d7701ec0168eba981f18e45c38667181d2dae31e840f16d530f61ef85aa9c43388487ac4c50b5d38865b885ac96d718f41ef8cc8974f38fc5d38e4a9e6b108c79a50f38a1a143c5ff8b711b3535166a286409c1b02ec5a14f318c6e0f0c2de8db316e23cc287dc1eb19dd42be32184ff215d2ece2e28bb29eff43341034f118c7e09640c28fa8966327cc2b589f49b670f0c2de8b2c9d233a445a150e783ce439a820c60b1ebe1b0467b4f519c5a18f2583cb6f1e01372e0f38e5e9fb70f746f94c2b8c86098c1768c2a99870b9c6614bdb9aca2f6a661c24f198534fe0c28d3e9cc72a7c54c81ef17de3bca719cc4b1c6618ea7f7c19b1fdd38066bd881f1785359e31b8b6701cd38ae32082d90c2d427e84f863c98f7066c63d50a3a14618e2849d0930c7131d65d58c7495eb2bd471550e5a1ca18d275dca931d752ec65d88d66a02b2bbc80a4b898b9e2e22850d0a10c7d427684e8638a0f341e431e4d519aa218f283fd07f0c7d3afe08986429a5334a431f4f159ede175a87cc64319f21b5c6774c4d80a2313286bc50f21ad3cae795863c99eb33d431e4f8995e63e2278cc50d1e3143de0298efc9ebf3d7c3214e0f953a2a647254dd195462a7c7254d3f85ae084a717c175043e3dd25b0c54d0b9a2d826fecff9190a0b048484b19806234925bacbef1fcd2ab667e8aad19f532b6321860d195942de1a090b696bf05545af4ff59fea2dd285ad0b50c8537fe1bb84c7098a37fc58c807f0c6a148428d8dfd06ee31e41d383a51bfe38bc69f8dfd1ba237fc25f863f045e14842648e0f21ee435c87c4d3f8c82379470790d70c1a34fc7b04b198c7a0f7c58c4dff899212fc6e8863b1bfe08bc78a8635098e13141bb81050c7a33a41ef8c1b1d7d3c5631d863f00fa3c546404dff845e08c46ff4e2f8b42374426284c7045e08c41bb8e2f1bfe18ec7078b189c5f16846e884bf0c7e37f42908e2f21ae3dcc7b08c4316de0f2c70086389c5f168c50a859f097e18fc25a8cd9128224ac26284c71bfa146c290823106ee18ec43b8e2f1f56306c430863d1146312c5db8e6300fe021c6bf8e1b0c6a1e6463c87af178e35ec75283a5074e362c436888311324134761894d12c240647ed8a3f1b96178c5838e971ea227d44ba881f1c8e3fec78e90412072336c744897b13c630fc6d94fdb821618ea717c63b1ba238bc1bb85a11ba212fc31f84c5098e37f4117851b0a4208a42648fdb0c7601f4598810b0c752cc68548dc5190a0154101817319013f6e31a8c7920f23e141c78ceb1ec22d2c78a8f4e9c5f18f404584bf0c7e08bc2648f151c5d374626284c7045e148411483771ba23f6c6e884bf0c7e13146fe852116623c447bf85bd0b5a2dc486b90fb05b23fe470690f29e232cc428d8dfd0112022c6e884bf096a14842648f110c8201fc3cc8e631c36021c3d786351d4a2dac1bb8c7907520e9c1d583a51af608a430386011c4243d4320860d0c76182c4c288770c02181c61e89f31cfa021c03f86351d4a) (ReplayFast.packedGroup 6 0x3c1e43a8cde95eb21fc83b505d8c8203046004bb5976a406c4189062976f2edc82e4d859ae23e446c08cd71b0940764b1901c997b258c65e501992c640626c3c96119793dc67b88d869a633dc44a74ec39d86361a5e7c897179d40e644b90389c0338044364e7d9c0239f26bdcd7b10d93e466bd886e9ae335ec73e4ffb9ff635c26b4cffb1ad12f267fd886a97832f045e44e1b9782386a5dacbb5179134b66968638a1a701748694ee59dca3e4254aca951a612c2e585863c9dab06b476a4c1f983e18e285ed0bd0c852dce2828b72998f17e46634ebb833a3aea57ccaf915e9398e2828e629f4f109c7d34fcf9f9e190a729c5011ca534760bc8d1ca02b2bc480a4b0b97820dcc7008b0b1e0e22847f18d84983314c460c4ddf896a14e45ff8d549c8f18fc0cc8b92a0bb360482e4d85a09a2e3282ed05d17192dae2e084b50b5530962618c249f8b00b406e81a51f89375e5da8e1a978f090c0ba8d96984b0c946124aa7954e22845e38e011cfa375c6c0886d10c22dac31b4d5f8c7621dc6258fe0954f2a9c6af881f178635ec73e8d851abe37b431b4d8590c221b46c08d851c6e391c5e0879b0226190c6f58636954f041431d4cd78c7621d466b8fe09abf207c5e18d7b1abd375e43b863b1cfa312c6bf4c5f9af63c1e73e886f1b01374e0f48dd29abf228c5e38d5f10ea18ec73e8d7f1b02335c430886ca0df3d842d84d6b9ad641ba762c93f12922da26accd590c7d41be8378ec49a9704ac0a08d4a97b700ec5c54c7996fe05746fd4b9783ce38ba69ecc4b1b512c365868d3c9b57281450385971dee2e9c31b4b69a0d62da4823501fa08e407c7bc8daaa17336a4777ce0f1f72403a7fac24321dd3cee31e83df1e75394e2148e529fb3184c7ec4ee5877e3b942498b409e6718f47998cc8963718d402a824302a63ac260fc03f183d3cee31e83671e7539de3208f5d1ced2af660a8cf69dab0bc476a4d279ede3b2426b8b929dcf17242da85b095ff2bfc57d8afd166615a45978ee70b353c0631c803f1e012aee4a0863f19b2362a7e4c4bf1f912afe55f8abb04113b1e5ff8ec6972718fc1268b929af3044c31e4e518c7a0bc47284c7b87e60fac2d54cfb8c7e05fc0d58cfaa0bb38dc8264c6b98d61902577caf315de417275ec54b1d79315e29c8c56a0eb32141639074a1ef2fbc87b8b42991f0b4c0f58c8e9b13066c83f4f1789463c5a6a4c637062a35226c3cd871b123de44a64e65859e39926acc03f056633ea5e5cbc1179531960608ee899bb2f5c66e817d18c93ad60508059013d412641c9048975b131c6124e4da1d239345c34e4f8c7e2a845518e4e9a3b2a8c54e8d1c96b3090c8084fe1910622626a9c643059e07ac6a950118bf24042705c1eb1f45408e6fa90ac974f3ee45d34b7583ce2dd2727c24d1c9d32ae26390909e7b24ac79e893320d632aa750c4c9097e3c4286bc34321ad3d0e8068f431d4141662118cf8998f321402a82029a1730b432785f50be52dce02d8e629ddb173c7768b88960b2c1429a84c716e614aa635cde51a8936562e784bf0b5d32c625a8cb0982716f46094d1d97de05d468e502d8b7640b2654cb650ac5374e0bf8dd2994f3db41698cf8998339647684d2d81823b246f48bf70b51410682086429dd33ba431c4b0d961a34b2855c639007e18e405f8ee9856a2e2a5eacbd521dd3a4683f8efea11b18fc5e982b5211a3a4282ecbab20b933fe2dc84690a7617dc67f4d6d8c8610ac6b64fad8c8610b48094de99d923dbc5c54f67896a16ec2d54f819ede3e0282ec5cf20b9393e31f81991c9d3e5e7b68f969d430f7c7c2507997de3bf274cc5c507863a62851cde721452b165658ac5181d2b265688ac9181d302e2568c0a9d9b2dfc0ae8d6099bb337414182891d99378e06f8de30c7936367b785cf1709314e31e83df18a52f9e6958be71b192ace25a8ab29b4f18dc6d39079020e2f540848b3f02e608dc31e83731d423fe46fd8b4d0c72042c85f8d6d1ece377471782231bd224ac4508c4b0c7a0dcc75088771062380408586390212041c83c8b3f02e642fc7d6886110da220c44c904d1d86369c11b8bd51ff23d9c7178ddd0446392c1128221043a3ba44ba8d6d130a3b2c4f98c67187e39f46bf8bc71bf62dfc5a68bd9147e1a0428785190a42147c6fa90ab218634cc31a879b19823e545e0881f13c632141668d4d194e3db481c89331952253c80e8d87131a30ec6ca899f1b32367463586011eda278c31e846518ce11dc23f8b7f06e63a844508c45077e2dbc2b6857b0ae6342c2b2805f0552170c3d78cc71f6641648118e0b1fc20e445ac4c6b97fe31ac31c8d6521be2eb481a80b91d9218fc75a8d5901ee31ea635cc6b038235e46938231045a0a9455e80b91a162d8c1078dd305220a5458d8ff49bd3376c6f490ef00ae015466086351dde33ac5b18395072e0e3c85c8b9718f22f6c5a1851b1e0e07945f350799b4e0424083863d06e62d1c54990790a1e14345ff86371bea42ac62f90c31982439283cc63901c6369c083810917b21a04085863d06e63fe46778c850bf208dc83c863d1ff20dcc6d38dd7154e2a9431b8c6b2055375e31c80e31ff2375c5fb86351bbe118c31b5079a1ce41e4617854b1cc218fc7758dd7056604b431a909f0c6d41e631e8cef0bf208dc32081e71c5e)))) (q (q (q (ReplayFast.packedGroup 6 0x104c31e84bf0b622cbc7338ca11666054c7e08b2109f62afc122854b197231747138af916de10d477d8ef91f5637a48748b8f1ce62d445864abf897e2dc42a58cb91c4e2dbc21a84391f5637a455f8c4d1b792ac67b28243093607045588cb300622fbc6839001164601447dd859aa1a343445864cbf92f23d544c48ff31e7e36844f389f9141e31045ae8d75197e36dc6da8db11b8e328c57e4b139a56190c31b8be709f617ec1e1908b02ee08e458b4c9b96e2327a58bc0550252365a5f3cd2b1ff2378273cc41d1c3d31a61ed90f29f573dbc7264e959d2a18f2855c16121553a560a88e949ba73a8c31e80d901c2037c31b8d2b0c86374c32083c30bf616f485d8c9f1b36131431f8fab19ca06148488fc11f4a18ea6e9cd2b0c863a8c31e90db0c7e374c634863b0bf6104c73c4ae982ee0f0c2fd908aa083190c28290409747363c5d15069a0d236645744be18c8202ec1478c009a2f35d45ae4e578a960d7c72b4fff85723ffa7c4cf891d0d3ffe0b18ffe9c4b19047128d17017e31ca77cc63f1df22dbc61b8be1168a0c8c5f34d2b9d46044c31e4e6d9d5639b2586c63f0b7a0f0c5868d2b0ba62c5c64d8b1317d210027adc81f17813d1650a8cb69d1f3d847474ccd81be03842d54e1786be3b3a6decdbd07352c4623c84830c9d3a2e66f8e8b213132e61b88cb89d1f39747474b218c6e11b45908b111c2d429683990a5199a3d126b7c5a51a813ef67b08e1e97473a045d14d9d9b3a3ef256acda315a93ae640f8bb49747388c5d14d7f93ce35fa703c93f0c7e362c8388ec2974736747aa8fbd9b463fcc56acb5d141a367a575ce811eaa2ba66ce8ff31b4628345bc8d9f996e35d261cc99b1871406e41c901a9b6f36dc5054b099612367a775cb0913fd3c0e7818d9e9aff3c0c4ff4d93931a364a6b8cd711afd36066b88d809cfb39f46c04da3947e368a620ca3f188135d651f8d749b7729046d14c93948235d2675c05719d53c5e78b8b40a0173db48054abd957a190a869c67121a5330e16a8cc296a72d4c31c4c37986e18ea632cc650c7133b6676863c953b2a8c54e4e4f9c9e18fa718ce310c7539d673a86409ff72f247fd4dd3832e374a75dca8f1d75416e82d8c3297932f045e44b319662324a6fdc37308f637ea5bec37316f93f361218fcc9d473a8c6dd8ded0c6d36ee082863a956f2adc6dd4fb184b200fc75a4cc382ce330a7dcc3e707ca4242751cff906e618dc22f902a9dbf3b7c6d44bf79d922fda84bd0971d45421e8438bd29c7f38fc7dc8fb09e0b0bbc7df50f18a8214c42944dbf930a36fa65ed0471fa13efe12681991f7d36fe6df8d8713192dee4c28c3f1b1d361e6c38b7b197930ce49f863f20ce30ca779c05b04463bca581c4c91709393e0bc8e4ea1f707bc87d4c638a66318a7dbc93512922da26d7d0711b5d2bf649590309c8f18fc15a8e469833150460c4aa195462a846484afb95f62bf47db4b0196022c0c7db4df395322a6c6484c339c3a41c48414fb19f62392a7f5c975187e3faa61bc443186d2d566e88b549a7b1e6c5e58cdf1a79327626884d70b5d33861b98ce09fef3fdc8234d518c6e207c71f8d50a03f407c4bc4e179c2e3272829c4cf09ae414a5a9cb5301f6102a64ecc9d168934ee8238cbca1130f7c844505392ae414a82dd0671f1d420e4999082986330c482d4af590d22bd2829c93f20a5420e698901c98d304645554dc9834608dc6e450c78c7e061412c90c6a0cb07cc11b90649f1f336470e4cfb98963f4a745cf2f1c95337666e8640959b24d465d4ad395a62b3271ac63d00e238d26f0cde10c853f7607286389b9b28142ca8a069f6f3edc66c863ea14b41cc5bd90189aa3418c66f4edf974e337a80ece1d203a2dee7bc89489efb14444ba4fa186e63dda555cebb167d33f631f81db049633f2746c63901be3a345558fa0a01715bc80550278c7a409c6134f139ff233ba751c63b00be1a047514bc19782406c4188bca9fd312547f44ff19fe20bc47898ff105e20bb417382e10d2e0a6c1518f7d16f62dfc0f3863d1dbe18fc12683df0b82015411c8d510c76428c104820702ee32142b390a51b9a10b47ee85b10ad233cc7458c81169a33ec7648f8e9b9b08e40f380550c7a3b7c31f8b7b16fe428c23b86b5049a0f7c67a8c531b9a01f423283df18d23b7c31f8639047201540f3824d210634ec61983df0b8212d42d88ee71d9237cc87885730ae230b46228f0d1e0a3e3a878c239037a43c2619cc3318a23bac5748aeb15aa3b726e6c2071f363e5c87c821b02fe3202789c63d0c6a0d9c7fc8c529d172d1c5ff50a3a14618e276ecedd0c993546178847b0c792dee31e83df16f618f476f86390c7e0f7c6a88ec9007a3584215842d1f1e2d346404d518c7a3b7c6a886350472015431c81e70c7e09341ef85c119f63a2c6288b8f1bce08241038177190a42946408b471e323c4a5bdc63b08462dec76b4d518c7a0f7c6a84f7d9fe20bc46e7863c9fe32dac1ed83e317fe2dac1ef8f6b0c792af63068abc9a47416c7e990391f33312c7834d298c7200fc0b08ac6978b1ebc7528bc496eb207c5da4a9d849a2a740bc8b74a147088c10f90a29e0b2ffc1b68c238a8214c42975099903e35a273ac265030239d284fc5f909f63b8a780c63902c23c027f1cde7170e2fb405d803717dd) (ReplayFast.packedGroup 6 0x32ce3cc87af2131330e1588cc29653041431d4b0f87b63e9a745c8610c7621dc6258e8a9f7712bc29c854b06be31a42974e8b9d1636a276dc3a71db52dae21583e51a652ee654c8a9b2119353e0298143044e353a5c9c63f056a00f40d78b92a11317248444ffb90c2207c5e088690c6e3fec5dc8d229c7f36347c64d239fa63abc4308d231fa638cc71f4c698b8231a45b54ef38846332276cc35f18ad3cae23183df1e5543a60f590f699173fe40858c8a9ba73fe40828c52994b40f487b4c578a72316425a8c571d0d2e466bd8d809e5f228c6d44f9d9f3a2da2818d0311b6141a64c289791b7e41a2648c92b197541960439064a06321848188aa11be632447fe8f2ea0c31e6431a87af20c13cbe7978b90978b1e645e28634979f37fc7df4f99a0ee3e645e74e9d9f6e25e2834c98920d12de64f38eeb1ffe368c5bc8e9d1ae933c660a8cf0988327a46204e7f941a39fa60bce59182e32926e4c1e705e23722830cea5172131064fa8da113f2283c6208b5d20c235d26cec9e91dd52b5661a892a9ac7358c25085590b0d39267db90471b522bec5808e4896132c2456a4daf927e18fc6d78b909fff3c0c6d08c6713e93ca62828f2896f724cc4c28b7b1b7e30fc08989891d023d547ff4ba392ea381c5d14d5d8c8614346ae4c958c8227d464a8d9c9fff3fcc79f8ca0a09f16f48274ca1941a279c4fc8e7e974730cc61d8ba29b3f27e45ae8a0f1b3d39fe7818e7e9747261461f8ba29a570144111820895d33a8c31e8ae91a563284082863a9943190c3068ca095d32ba4695864309f617ec7fc8cee95d334ac32185fb0c6e0f0c84581770b7a15943208ae9056a3ffc0608dd3048643a42648ead1db234ac32190e9083a106c7b04ed9a1f2378467c8ed903de3bcc0c2900aa1d33a8c31e8ae90c823ffc060815d0c6e16f469586430bf60f0c2b282b51cde43a469586430bf63fe487c50e9830a0b5c68d90e91f763bcc7fc90fa9ba712d469586430bf618dc1e186411ffe0304751863d02ba16f42b28ae9056a39bc7fc90f91bc233e476c81ef030a3bcc874900a9fff34ac32185fb0c6e0f0c84581770b7a15943208ae9056a18ec2098bbd19423db40c28fff0486374c2648ead19563a8428e83db17ea2dbc21c8435161e346a6e9cd2b0c8617ec31b83c32116374c31d8bbd165216f45968fff1eca126c6598ba504863a8c31e8ae91d76190420990f9030a32847b681ef02ee15942878e7916e20a7c133829704ca3fbc7ae8153164216c46838d01038231cc0278ab7165e2bfc2358b5321bd3ffe25a8ae90c8234ac32185fb1ba618ec2098185194218243028f6d0c6e0f0c8458bbd165205dc2de8565056a3a8c31e8e6f1ffe18dc751863d15d234ac32185fb0786422c5de8b291daa39e27ffc50f1cf22dc414e826704ca40b40a98fff18e62cbc6028e9516fe2fc4142828b1ce22c5a5f8cd1b16de2fc461b8e5d1e6230645f44e939d26421c6894e798c8639e48484ae99d4618f4574815d0c7e19046e986370b7a12fc737906f053a099c1328c73184d41be31b863f097e34ac7fc9090a14b419c8524ae99a56190c31d841317e62ba2848d0bb07c64242574c2431a56190c31b8ae9162d424632185fb21760f6c8484dd38c6e34ac32183c30bf616f42b2908b1ba63fe43218cef17ca2ca428785690ada2dc45f8906e9ba734ac32185fb0c6e0f0c84585bd0aca374c751863d0c822f9c0f78b290a1e2dc46728d2b0c8617ec31b83c321162f9c594850f16e219042de8b2d0aca3a8c31e84131f822ac45bf815d1626061415a8c891f4a34645b78e8f0b3230dc5a24b139d46228c40f8bc31a56190c31b85bd0bf60f0c2b2908b17ce2ca4589850f16e22cb42098b210f362f047c8863d1562057466b904d02c21ebc6c288750c823f0427d8505187e26144d2897513ea278c31f893f1c0e12fc61d8e671062363c5f08e81048643341bb8e25200a0a342cc8ba71c522ec46018c33126a3b147118cbea19b34ac32186370b7a17ec1e1856521162f9c594850f16e218fc25f86411cce2f84751863d165a104c0a98b2102ee015486690e099cb18ec0ae80c105ae339431f84bf193e399c2d88d2d1c9a401c84a8e8d21a62cbc5a88223171e16542cc90d11ce52ac6751863d0c6e0f0c69586430bf616f42b28b2d21162f9c594850f16e2104c0a986411f822c8428281ef02ee2ac40c282b519123e9468c8faf017e4244879828d168e3d5c6398b3f009e090c5574ab19a56190c31b85bd0bf60f0c2b28ca1166619042098fc121162f9c594850f16e207bc6e98ea30c7a18fc25f8c9f1cce16c45f08b2f1562030482e90071d1a34b48698fab0b322e3c5f78e7316a24342558cbe71a56190c58985050c6e16f42fd83c30aca190431f84bf1cce2f848458b290a1e2dc4418893f103e2f0c596841316421e6c5e08f911f8213ec61f8985134a25d44fa89e31d46228c31e88751b0a335c8268e071876363c7408ab100e20ddc71287af200a0a342cc8ba7208a300c5d889351d8a419c6df8cbe956334ac32186370b7a17ec1e1856521162f9c594850f16e218fc25f85b1165e19047338be1193e328459984fb02ee2cb46e98ea3184e0a8414c8ab10c8234ac32185fb0c6e0f0c845817717ce2c4c594850f16e216f431f8c9f03de3a8c6e98565165a)) (q (ReplayFast.packedGroup 6 0x18e47ad8f9117e6218471b904d176e1ebc31a8ea51ff63dc431e89f50c82391c31f893f214a419c76d8e470c7e190c691863d0c6a0bc42de8c25193e0f6c75b863d1a46228c3cc8e1b1eb63e445f988611c6e41343d786351d4a3fec5db8f711c8e429449f863f130a25d461f905b1b1e3abc6cc81e705e216f43218c9f07b6285417582e50c820d7c115854b1f7612fc879892b1f1a380c2978bbd1266174c299853b0bea330472c8b110c9e414c80b8b5712f22d8c5c18d5b043a325276dc9a5186a0d7c2a5892b1db63d8c4998ec312ea252450a9005184a3cb4299853b0a1a143c5ff8c1516e2343275bceb71af9391e7cf8e47134a190c45187991c363d6c7c88bf310c238dc8268bb70f5e18d47528ffb1ee226144ba8c3f1876363c58486351c8e413a584c94120b63abc58489a50c72190415a8d230c7a037c0cd82e305d241fc67e8fd0961328545848ed91e7933f631a85390c720ad483f818519fa385c25a8c6f216607740dd81b91eea08845f78de71c2a02ec6074e479f3e2fcc31e8d2305e216f4126819905d60b9431c8641056a061445187991c363d6c7c888611c6e41345db87af0c6a3a947fd8f71130a27d44ba8c3f046e079c61d8d8f172e391c1af85bd0c8612fc64e8c9f1f1a33041ed90f31779391e4a08e4719fa41fc876905b1d923ff40ee81e11d5e366477589791c863a2425a81b91b5239bc7ba8cb30442088c5f788751c2a02ec5648ac51d253bae31a835f187e28544c2898917063fcc7758da11872368c6d88b5d1aea32dc5068dab206e336c1d383191a5e14e469b84b518f534361df8d0d1c92037c0ae8bf7087610dc7934e4990ea32cc72489791d2e2dea7e8c9f512ea1e644518bf31c363d6c43087af0c6a3a947fd8f911c6e41344a0905b1d5e3d547f99067176e3dc461d8985187e363c740863d1256390c7e8897918822dec7f58afb020a3eda827c64306be3cb48028c250a9612fc286850f0a6614ec82784d70ba6172c76883a9182d36ae31a8ea50f5e228c41887991b56207c6b54fb790ea32ca691cd230c6d33062a58e030ba63302691c831178a228c3cc8e1b1eb63e445f988611c6e41345db88690c7a041431d887510fe348c7b88fb718763e7c4ba50a58c7e24fc8524fb797e620c45e287991c363d6c4308869114618f4082887510fe348c31d86351d4a1ebc7c88e37209a26144fa89e3103e35a449a8d311f6e26948358d871b7e364c6cc8f551fe6334c45187991c3620c47ad8f9117e6218471b904d178a21a431e810510ea21fc69187af0c6a3a946b48fb7134a207c4f1863b13ea2bac31a835f134a228c3cc8e1b0c7220c47ad8f9117e6218471b904d178a21a431e810510ea21fc69189351a6218ec4c289f50c8228547cf8975187e3b2c80e8d8f1c4638b47408f55007a3fcc5ca8ecf125632ec7fb8fd112f22dec6208a05140e36ac7f58ef70b2e2f448304aeb9f3e2baa669c6430c6a18fc61a892b06be269475287af130a27d43cc8f9f200a12fc79689751fa214cc29d8ebd0a1a25e4620904f16f63fac2e985cb1b56334c6d7506b8c6a41ac5b48c3519212bae31a835f126a34c475287af130a1e644ba8c3f203a363c7118aeb196a3fb46d58e331f3a3f42845c3bf21152bae4c28d9315d630fc7114fb79f6e18f40828f9f0c753ede5f9863d11461e6441881050f5e18d47528d69103e278c4c28c3f1b1e18d41af8bf310622f1431c87991c363d6c4308869114618f4082887510fe348c49a8f911c6e41346988975203a3abc6cc8c3f0c76043c3d7898513ea190432185bd1f6e079c11b8ff91fae2f3c54b8b4d02e63b2c85d8e1f07b60f8c287834f19d637f46cb4a97952e2a527dbc63f127e152c76d84bf1f6e39bc4bc898917063d3c50a8fbb20d22de44958a05140e36ac61c8e8520613d3e4fa8ff317e608dc5cb81e7187e25d431e8e45020a21d431d8111021e18d475287af10c2228c4188639130a19043cc8b5f1d9638b47a790271cda39540ad8163206e403c73f89f913ce30e46d88daf1e6e3b747254e979d2e0d346e64cb592ea261431a8d31203a3abc7f68aeb1fa23a5c835854b1db52fce7fc8bf3196a18da761cc3f130a25d47618c3b1b1e24fc4fa86411266420c5d189491d5e28145038e3d16120a3c6518cbc996b32d45d986430c6a11b431c86411d42431c2fd8de10b7a0f0c6ae8cf91b663c8c28790dd1eca413c599849b0ba636947158c291e6132d65f98637176618d4236835f0c8617ec2de8de1078635746d98f2319f243742878f6516e2126c65a8d77166a2dc41af8c250a96389c58f8d0f19063f1a59acb350b62145c7044b35966a2cbc78a4e099c123cc27f1cfe30c712ece32185bb0c6a18dc5d9831d08da308486e4fed9eaa2db44f18b789d5f261461f8e22996718d47528cb29fd726147f54afba06e412c57d8eaf1fd92c267aa8b6d13c63bae4f38eeb16123ffc6338da313ea367a5d6c643175a2c3c6564f399e722d02763cec70c85435632185fb21a92f7e3208185056a346a5d9c5fb0c6a18dc5d9846d1b660d0c1ac8bde976718dc5d984931d312e0e4c28c3f17053a6631b8b711d3218da82fcc3f20bd38467648e109e73305460890b69b9b28145038dcd1e7238f42cb8b11189135a6430881f10ea35a431d863721722eea587c3bf161d) (ReplayFast.packedGroup 6 0x383c67d8f711c7e3c1c0ef8b4f0c6a3afc79d9065134a18e401f8cd903d609646c69003188e27cc65890db17e532c64a08bfd171e31ac83385bd17e63afc31a8cb11c4224ac5a48e4121b9315e31b8c571cca38fc783825916ee18dc71f8f070c7200fc6524c8f86be18d2652c2c703d632925bbce3f0c6a3afc31b8f3b1e0e41945bb4e658f32386c75188611af618dc7ad88a3176e38fc31a8ebf1e763c1c8328639007e336416381eb04b22fbc7328c8f13e621d462b8941157640f45a18ffd21d2016410c8b8f1ca61e6470d8ea310c235ec7ad8e37114641347098fd320ce269431a8e91096a3c247c44e9192562fcc72090dc98af18dc86d8bf29e0f2fcc86d863e99f730c467d8f0720713ba631e847508ba34d27d4c639007e3ea41398ee89c7f3afc71f863718ae3e7c7484c578c6e3afc31a81131e7538fe71f89f30f32386c75188611af61ebc31a8ea51d7238dc75f8bf31722261431b85bd18ae190c3068deb161e228c8268b8d1f3e436c87986391d6e25d431f8941157633cc67b82b520ce416c61f8cd9190a10a483f90731d5e38847de8bef0aee2bcc78c8def02ee24ac5d789e31c8226947408ff298af18dc71f89f31d7e2fcc31a863918ae0ad479d8fc920fe3c146a98e3f13e6315c31c82b50c6e0b3c7e4908d0c6a0d7c0f585bd13e618d462d8c2f1ed22c1427e83bf166238826a9c2c71aa607ac68e508d859e07ec1268c5a9e0b18e471f89f318ae0ad431b82cf1f9241fc31a835f030a16f475f8bf3161e43cc78286370b7a2fcc75f8b0f21e638fc4f982cf1f92315c0c286390c6a394c7b481fb1f864232782c2c703d62fbc7828eff1cd214aa7e4d0db17e5315e31b8bf321b618fa7f9d03f1eaa3fca6f9caa11be63ff271fce3f0c6e315c7e48e919d7e2fcc32185bd0c6a0d7c2a3901321b6141431c84291ee62ef47108f770a5e32147b781e71d2140563218ebf06a62fcc31a863f202a12942a88f291822079c7ec8237044a3dd457b8c97168233c460a8ceb1f353f2662b8f9f1d7d315e31b8ebf0c6a3d0c089863c9c7f1e6470d8ea310c235ec3d786351d4a3ae471b8ebf17e62e444c28e3f0c8630fc31b85bd1bd6228c8268b8d18ae079c11b8ebf1c7e190c31b8bf3161e16f430686391f3e3f248798bbd19ee32147b98b971f1a3dbc83f4c57934a394c1af8fc912ea315c75b863f12822aec853892b20b633647208eaf203d33a65b68db69c7f18dc31a8ebf02263cea782c1eb058e08dc5cb81df17e618e431a8ebf1e7607ac16382371e0a2e5c6ff80391c7d394e75f8bf30c6a2c3c7294c3d8b7a30f47d68d6d098a3ef275fcebf0c8618dc31a835f165233a280cc985187e406466c907299ab388c82f8cd51e553afe085863aa03f40fc7aa8989203d2f164188bc4a0e31e647ad4ff393123cfc68b4ea39d463fca5dfce23177d43764f18c3f130a41cc86e5019927e18fc80c907320e2390286ece811a763abc86e4ff39fe63afc31e4ff39fe62fcc31a90d71f16143431b8b151f79347687b82711a3943767aa8f02977f3a047aa8bbe9fe72fcc31b8ff30c8616f42fd90dd2122190c2de90dd083610748798e210ad23f3a848d09119f232ac2b683db17e93fce31e811b0c753c0e4f18c671e063fcc6dd8d8f19262d726cecd9d13c6319c7ff8d729a2f278c6338f031afe345a6b9cd8f1b7235ca80fcf3f16da41546d08da316ba35d46338d8e959b2b3480f4c47859e061431c82b502c200fc12c8c469b6f278c6338bbf9fe63c0c68b4e9d927e3a7268bcda31b1e345a6dac9f512ea278c61f8f3f1c72261482d8db11d5e36d45df8db71fe636847a28f0a9e5725d481f4d91987e3642847c3df211d33b631e83df19d92fce5f98f2b021618ea5e6c177210133a631e8ce918a62f348064fdd9fba037c7794d739ae628245d08b5c9e172e846b98b5c9ca70d7c7298f0a967b038485d86369e8711ec7a14b37966e2cf45ee4ef39de618f2855c63901b242aa7a2ca0f1e89363e5068f449b73279c6dc4d31926a34c25d0ca15174136ee50a8dba9b4728546d14d73942a35ca839d0731b1d406680c8d8e9b2340646c84bc99792333a823d04712f534ce56e81531a652c6658c86349b5b36b46d74cf199e2190a832c2ef20c932e625b8cb89bf737ec31e4b6b96d618f2703cd831c0d3cae795811317e53cae31a835f0c7a3cac31b4ab5a18e18e2623cd29188e2ad40eb4bf397e6420c871863b0c6a0d9c6e986369e5b190c2fa860319e5321e31b8319190d2b9668d8ae504012e5e5cb90f697bb2f74299852e9d6f1e643d78ffa993716f464d5083a106041431e50838c762fcc321860f0a0a3fe467b4ad5a0b62b548414bf38c6e18d45f98eb706ba3fe46294eb79d6e18da750c10510e93ade3218bf30c6a37ac082863a97e72fcc31b4c018c72190405d8d1f18012fce31c86430c822fcc75b863d0222425c31a835f0c72058486385bd1d4230947968e6f1d7a399c2868bff16e2387c60a8b4b18863b2c5b78bdb167d3ade31c864117e6425c86386431ca216f464f8b6707b60f8c75b863d0c722fcc0b08087184e0bac17282510c82431c11b81e702223f5425f8b971cce3f8c6ad8ddd013a18e45c58ac7017e2d0c7558cd097e72fcc31b4ad595aa25025f9c9e30c7a2fcc082863a97e7190c45187991c36))) (q (q (ReplayFast.packedGroup 6 0x190c812863f03363a9412c8639056641fc8508ec70c1a31fc31e84231c16427c6a690f7153e378c31b4c7fa04a25047638c7f12ea3afc31f819b1d4a096431c82b3214241fc7fe8c5510ea1e6470d90d510c235ec7f0881f1782384c83b8bf31e76190c3068d59171e00fc0b08b071e22350c2c48637174e20c45e58cdf1f6a416c7578c3f130a35c46c18abb214e37244d28f5516da037c7708b511bca2fb44f98cd90c6a328479f85bd1ade2624643903f08c63cbc82150d597e63b1c79d90d498ab2fcc79d86431d8e1834812863f1d4a096475f819b0c720acc850907f18aa18d475f90250c7e066c75282590c720acc5f98f3b0c863b1c3068d59171e00fc0b28b071e22350c31b811101be017c0bf8f01213a3b8462881331e8e2d447318c091ea637945de8d65080e341262ac63d0846382c84f8d4d21ee2a7c6f186369a0b155c2ad8d049d8f18ec31b863506be374a63fcbf31e76190c3068c7e9d4b3a9431b86351d8e3cec321846306ba31546e9863a9d8f3a9479d86370c6a118c1ae8bf31d8e3cd43214ea58c6a3a943d7879911462fcc79d8abd21aa20c47fd8d69020a18f27fdd02512821ebc31a8ea511461e6431f8bf31e762af486a8ffb1c363ae47c8881f17924134580897520b63abc72789a51eaa190c31b8b0f18be360c55d90672032278c6cc8ebf0c720acc1af8c3f18ce066c66c8985208640fc4c48f3f194235fc4f98e7f030a36e47f58cdb0a72307462c8ddf1d362eb2727cbf31e7618dc812863f157a20c431a8ea50f5e1e6470d8eb91f22207c5e48c5f114641346c18abb128243547fd90672032278c580897520b63abc6cc88611d7e18e4159819b20fe30fc66c89851c9e079c11b8ffd172e3afc31e82f116be08dc0f390250c7e09345f98f3b0c6e2af43218b010c72037c159863502ba330c8518ddd1eea3f9c7eb8177171e338c78c8ec917592e5e43a8d69208640fc4c48b83172e18f47df808b1d7e3b2c7164b9793e6328461c8db119b636b46e88ba7172e32147f44b019e763e7c55ec63d1d8f041431d4f359e6a108c78f83dd1d8d3efe812863f1d7e0bc47df502597e63cec32190250c6a2af476b850f0a1a408c31b4aa195422c046f98ede957b18dc55e86391d7e39448128bf31e76190c31a85cf097e2c3c2de85b107c62ffc2a58f1a957b3cec812863717e6190c30686350b9e12fc5878c25195a2ffc55e8cf71bf20f242188e56a04b40945f98f410c6d4096812863a957b190c3068abd1ac63b4a753c9f3194138e64f18e3899f724ac5664ca1a0aa278c6338ca09e7718d4089810b0c763cec31b4eef9fa63bbc67d4de38c6a0d9c75f863f0336108c6f18ea71dc139f67008e7c9d7f3afc7b7864317e62cf480984271f3e38fc264863506be40540cc8f76967b38fc2648b3d201a18da59ec6391c7e132431e8b3d0c7a18e475f8f6f0c862fcc3068e3f099243ac751811102c22fe45a586370b7a3e3485d90f321563bb41f18cf3157a2e3c6a285591a8d3a8e71f90eb0332269466c87991c363a8c4308d7b1ede190c8388e37114641345db8ebf1f3e30fc4c2897517e618d43d78ea51ff63dc456a90a71d5e3d545b6863721b63b644a0892b1c8240fc4c48f3f1a2d43ae5f98e3f099218fc87586369a8b35146a18b6f1f013dbe71f84c90c6e40347b74e3f9d7e2fcc31a8e3f1e86190c3068b9121c6404c282863d1ee610a42138cf31e5a17dc31c86370b7a436c7c6863f0b921734710835f06a639642a38b3716220e7a5c8c7991c363a8c4308d7b1e86190c8388e371d7e3e7c4ba8bf31c7e374431a8985187e2e446ca863917223d0c3218bf31d7e183471f86370b7a436c58790f30c7e33dc2148e209b2b18f44508f3b1b2a3b5c5db904d104220c431f8941156a143c2868abb179633644f98bab214e33ec7b3905b12563abc720903f170633a25c8cea31e863afc7cf8c3f130a1e6470d88611af6190c8388e3712ea2fcc3068e3f1ba22e445e28c311f32360c6f58637114616f486d8b0f21e633ec418863f12822aec67b905b177633648538f7308523abc82190bb1f1a40fc1f18b8313122db46db8d1713e630e42bb8db11bde336a7a1cf431edd36565f98d950b7212fc2e78f251c062bbc31a83671d7e108c5ff8beb1dd23b8c68585f518c5342e5f9863519fe342a7a1c6351d7e3d0c31b4e219c423d846664f6f822618f2666cccd1ede34a26f5c6351d7e37ac31b4bbb8c6a3a943d78dd10f32207c5dd4e3f9d7e2fcc31a8e3f0c6e16f479d863902c22e2431b86351d7e3d0c7834b898c86183486d8b0f21e618fc6798cf7007e3dcc2148f8d04b2333470f8f6f17123ea45c58b8f16de3c642ac8d429e0f18dc71f8f0704b243d43cc8e1b1d4621846bd8bf30c6e20c47ad8e371146413440f8bcb18ae383c67d8e3f1e0e3634801894120ce3afc3098bb71ee2077c5a786351e7641944d28639007e33642de8bb917fa313c64789f3171e3dbc7418c6b1a8238844958e330a0e42dc72084331a76364443a8cdf1b52336c823905f1eaa2db478150f59c7e18dc7838c571b1a400c12c8ebf17e618dc58781df169e38fc31c803f0b7a18d45dc8bfd189e323c5c78f6f163a31ac87a83e31e71400e86d8bf29b1b1e647518bf30c6e20c47ad8e1b10c235ec4518bb71c6e413440f8bcb18ae) (ReplayFast.packedGroup 6 0x11ec5f98ae906e634d468d805501760ad47cb8ad31a2a346c21186411f82143c2868bab19922b0c0888bf320522aaa567c641059e33da69acadd02a634d2565cacb159d346e320818517e62ba432080bb056a346c02a847b08463dec6a68ad302a6301a7bdc6c51eda37ec31b502982e62d627b6c60d17e63db4814863f1d7618e27b6cf6d0c1a2fcc7bd8641205218fc0c28ded0d8a3e7c6c581ef0bc214342878bf918d218dc7a585bd16e23ef48408b1d18860efc0bb8b6f0aca34ac756900a98d331a431b4bf984862fca6c5c60d17e637b43628cef16b205cc7164aa7925633645538d8a9edb18e4814863f0c1a19045f98ecb1d7638b27bdd0290c7e066c31c8f7b03da40a431f860d0c823db40ce8bf9017e2b646444f7b899240a43068bf31ef61324306864120522fcc31c8ae910c2380486387ae9ef73dec73e8aba9ef7278c814863f032e3dec26486370d8a3e4c6178f4b21760f8c1ed8dfb1e363e1c68c4e7d95d2218473e8b8d1146403431b4e019c022dd471b904d1146403431b4f7b8c72183c30690290c7e3e4c6f68f7b187e25d426489a5128226145f989f50d8a01545df860d205218fc32082b51eda183c0c28fc3209600e43498d08977f2efc66c82431c3a3f7c49581b50406376c7a586369f2740a431f81990d8a18345f98f930c7a11ec31c8ae9180e3db430781e7205218fc1268641030a0ad455690ed1cb62b8c82b8fc31e4237b46b08fb900aa32145694f938c7240a4307860d0c8218fc15a824d030a3db40f38e5b1f863e4c3068641205218fc1268b9317e62a6c0d48e2c95372a6c03f814b1b952a6e7b6860d0c1e079c814863f15362a8c82b8ad1049a19040c28e5b15da0a0c05d8bf321da2b9c77a8c0e9f2706647904ef580fe056c0b18ef51f253c868768aad1e41301e56e8c070c6d2c2e5748861106222844a0863f1c362c2c867904d15763f7c7c78bbea05340a46e2860d17e63f2c31b84bf1e9637b43628cef190a12fc6aa824500aa14440ba8d96a05340a43068bf31f9618dc25f8f4b205e43140828874a18b18345f9902915d201543078c3f218a228c6e284bf134a218440f8bc31af618dc7e581531bda26144fa86c517fe18345f9902900aa054c75e8a99153631da75ecdc5097e37b475e84fb1aaa14447894ebd906237147b6860d0c1e37b48148fcb0c7218dc40f90c50a9612fc75e8bf315d221845e18d7b1ffa3f846c088a3209a360c0b08c3f134a26144fa897517ae37448248e131fa63dc48538bdf1c8a36a466f8bcb0f363c6c2868c9a97af25d47b6860d0c1e37b48148fcb0c7218dc40f8dc5218a228c5f98ae910c22f0c6bd8ffd1fc241340b08055187e26946c0898513ea19045f78b4317ae355c7d88c4d00b2353c49f8e07027e3d44853811f00763ad412e901b097e2f2c3cd8f831df9406e80d8eef186639147578da91eaa2d9c57488611542337c81f8f371c8239c44958c3517c52ffe3d78ebd0a962ed471b8bb71c2641345ff8ddb1aaa39ac78d8e3b10621e6c7fe8f8d19de418c7e985111efa36a47b88d971a62429c0bb905b1c8a3abc26a8f551e322db482a8e8719f640ea7a5c50f17ff143470f4c77848631da5efc64101760ad401f8bdf15a23442722cc331d5e3d5474e8b66a18b18dc7e58cc4a19f35ec71b8fe1219e41225b3d03b16da41526e2c60f1b8a079c3068bf3047240a402a807f0c6e18e47e581530d8a3db47178cc50b7a327c1f18b6707b643140878e450a962ffc6ed90ef1c5a00b46908f4b1d92044487283ad06be3b42777ceef1d42384a862c1e717e608e402a807f02a6190412890c51f8a12fc63b8f511cce02ec68f81831a35371631b8fcb1bda1b146e24af5976a2bd26e2cdc5215e140464d5055a0aa36846d18d7516b9383612181751c5e404487d50578c82415c7068bde9f9718e48148fcb0c1a2fcc6fb81530c82037c6068a8f15222a4c02a854b21ca00b47874c0da05218343208ecb1c593f2e3068bf3205219047658fcb00f638b27e5c60d0c8237b47cf8ecb1f962fcc814863700aa16f425f8ebd1bee054c3628c0d184a32146ed850d16e22d0457c83bf18862cb421a8e57163638b2612cfcb1b2e05dc68c854b097e3c6c61285e121162ffa5a0cb411cba40ca68ccb1b1c5937de8148df701be18e26fbcdf7205218345f980710c6e054c30786411eda346417482e305360a7431c8c0100aa058466e8fe31aae370c5c08f851ea1346668c8df7205218345f980710c6e054c6f686411eda3e7c31c8055055a38d46008e1920f6432c85681ef048a2f8c5704d198c1a2fcc81486410c7204446e18f5c9bef18345f98df720513c3e02a815304723d2c1d68ecb03460d7c7688ec902223c3a570ce3b15c22d0a567cacf02552b86320817d15c234627c2c47b06e6152c3068bf30d8a3e141ee83d917fe32bc5ce837f1cf5337666e8bf29bef079c11c82f11bee06cc0d88e2c9cef042473b50298c6e1b146fd4ded8c6e1b140898dfaa08341046f681130c7937b631b8ded0c6a410431b83df06ce11848144ded9bda18ea820cf3b20822fca82dd05b1ef23872864c4ad0a6243225dfd0a7177d2ba657486389c73410c66c903e9aeb35d471c8f44981b2c641c08c0ca077261461f903aa0c71ebc40f90631aa21ebc66f8b5521313cee75f8bf31e76)) (q (ReplayFast.packedGroup 6 0x34f47098fdf1fa6410c66d8acd1c3a33547aa8fea9bb718ec80986410182382c75f80551bb633dc16b8ae5157232045698ff515b6332a5acd0b5215218ec5ac817319013aa66c4863707be42ec80484c7098a306a6dacd890c6e36d4754892b191626146c48ebf0c6e0f7c4d28cb90c7e42c40f7897500aa30fc12189e31c5e42ec2de8c13163a43cc77881df1606310c1118bef20962f3475d8c5310ee1e6c58589f30af227d26dacdb51d7e0f7c85d84c7098a306c02a82431d7e32e431f8ae907be436463c90091bb62f1c6cb85bd18262c7467b817702e606dc0ef8c8118da374c0958d2519522aa42b48c650c8136d685a863a9fd726144c48feb1b6a40ec6ce4ea99b1218dc1ef8ab29917382c6458ea90c75322e31b8ae91c16322c65c863f1b123b347fc83df2186041c08286811ba6190406082b51d7e43e4642805518ca3444121812b15962e7c5d480e91ace2aa47584ecd9c1618dc1ef8ecd0a8e37026c4cd891e762e6c70585471b81362665c8d89197218dc54f8bd30c7e373c8498b85096a43c467a8c8500aa066c7e64cf58c7e18ec5948ff907be375405c8d4d18f233d47cb810708ca042473a8ee718592f4e8498da70c753f3631f8fcd17a62d0c0f790fb02f231bc6e04b85a12618ec6d38637197218fc6e780550486365c849863b0566066c0b981b9170a00f46405093997218dc54f863f1b9e01547bd8bfb1a3635348498039178e2d0a849ccb90c7e2a7c68d82b30c7e066c8494a9f80aa2a7c12182231f423dec82c4fa19b4e18ea54fc637153e32e46e780551f4218ec7bd8bfb1a9a33840f7907899c33e8485a863a9f4332e431f8637044612d41ef805b1f4243c46708637197218fc5b982d70c822d8425a83df1dce329c6af8cc30c9e04146ea4ce18a4e338429b8d3f0c823b9c7fc810519ee37546164ca79ff2329a572c64102ea05ec5724ab984862d0c6408ab902e608025cdcbf320263cea65cc63919722e6c8588f3b1c323f746628636997332e45cd8f3b1bb218dc1ef86391fba386483e81ef21862bc460d8f411ef635345ec8ef29e83369c31d4af1968e2bc45cd8f3b04863d043208dd90c6e18e47ee8e1920fa425c1ef8ecb00aa326463a8b19029a3bcc640863a9bb3331431b4f419e8218da65cc637197233145cd8f3b097e376431c8fdd21922c0c6e18c1b195e134c78650c997363cec66286391fba432425f8dd90ba6172c65c83df181614dc6778fb30c9e11dc22c4c0b97363cec66286391fba302a677cd5f19de2f9484b8b331dc932e61ef8cb8973718dc25f8b9b167633147ee863896772fcc7a0863696732ce459d8b3696173afc58586429a6734cc7454f9b80aa3e6c3214da7820a369a75dcebf1d76190a66accd51d5d38e671c8e9c976f2edc55d4ae995d24102778cef10c853db67b686429a37346c3214bcd979a190a7bdcf7b0c853836706864296d72dac3214ef39de6190a7f8cff10c853e867d08642a02340443214b5996b2190a5b9cb730c8533fe67f8642a1e743cc3214b6196c2190a7cbcf970c8537066e086429e1b3c343214ccb9996190a657ccaf0c8530b66168642982b3054321507d8a1a190a5cdcb9b0c85425e2878642a17f179c3214dc3885a190a858c4fb0c85330e2fb8642960710ac3214b1d8b7a42ec58e8b029857042c31d8c2b08f6330c858863699870dcc615c1130c79424e5e98b849ceb190473a90929fbb3fe47ee8c2b0c76330c0848dc30c6e31e485f8c2b0c76041431e8f410c6d42fe32090bf212e0ab406082d720fa38c45fb854b16c60e848698b87171643047ae8aa5217a08e402a81e718e6055c6f38121040d3f76615810b0c7530ae61586371fba044c6bc84231bf53f767ee863d18563dec81c84fb03de3fe46a68bd89fbb30ac7ee8f7b1a66370c31b842308f63e8c6fd8cf71a6a01fc0f785210a1a143c11c8055204637d458c9035188a3c7c6a68b6f0c823dfc56582ad02922e1a615c6431af218dc6158f410c81370e7fc8dc29837306c3214dc386e618f46e18d210c863dec082863a9a43044c1b9863c9b870dcc31e81130a4633da639c099075a34926d3cda70c8531f60a98c7c9d4f3a9c3204bd9820a18ec088810f00aa037c0a9824317b243bc7168c731b86348458d802d1d9239841af8099075a3b427b6c5050c7e13ec0f78f3b00aa044c5948f6d021e04445558c8d1fe941e683c8d898c7e0acc6c44bcd9e763aec5944ef18a1e07bc7788bcd20013e6e7cd8adf198d40e608986431ff2041481c8cf69abf17d432150399ef618ea705c5050c854166321842320b2382c7cd5063a0b218ea5bacd3310c21ebc5ba8e1320c640e285ac6431ef642d282cd0590c8535ee321850f085a33da6ebc63b189621dc4308dd71af6357c57a50599ef641627d1c64308463dec27d8cf69d77346c31e86391d763e8a810cc8517c93e8e68d863d02263dec6468d1b0c7a3fe47bd8fa2991b3fe46428be49a37346c31c4fa380aa044c7168fa3191a3fd2699cae92081436686c8d329a37346c31a847b084640845cc83df0c6d346e2118ae900aa3dec68d8d4d0c6e108c23d83731a6a2b3c7bd8dfb21623dac088810f1f46339c286850f1bea32b47d383cb16c932b66568b471fea2cfa5b2cb651a952b3e0828dfb0c6d346e68d84231ef62b3c32081850846) (ReplayFast.packedGroup 5 0x3fe461581050c793fe67fc903916513fe631c8ff9216207bc31d8f7b21de2ca47168f3b0c762d1c7bd90b1165241f460a8d4d1e6607bc5ec4b29985618f2877cf3b00aa090c6a690ee9e7730ac31e8f3b165130ae61590b49ef730ac7bd4c159856305283ecc2b20f942c661590b09e7730ac79d90e30c7a382c7b58bf2a16b0dcc85a4f339e66327c31e83732169327e81c8639193e3ccc7b64c9f8c6e16f464f863707b63ccc662863d0b7a43cc81c4f338c6e3ccc1ef8d9a9e67044c31e4d9b8b7a16ac6cd81131e66042c31d4f33898a3cca85ad0b51972404c5f98d89047a2b7431b83df201a16f46ff8d9b098a14848548c851eb201540838dd31d662f546404add9972404c5f98add02a643645b58dc30c6e3d8480650b58c6e18ec65c8d89216a14848064cb98c72362431b901317e601541ef8cb90c7e373c11c8bfb197236248098b9297f718ec7bd8bfb18fa346c0f38ed520a2314c8108f7e97271904060863f05ae2e4c73b50139b1232e431f9013049a26147cd879b1c3618d44a089e31dae06b431b881f15d20f7c6e785bd178221844ba8f911c6e08e402a8c3f03ce2a7476a88a1176e41348539079096a3fc48168ee710623d2472f85cd17961ebc7798d330c7621dc6258b7520ce416c71c8e23170626246cc8fe9190a357c661901121ce3f9461181771c9636b485f8db11d8230e47ca8ea70ad632a27f4cfe9208a2e9c6d68db118723a9c69385750ad63f6c6bd8ee4a0f33b5c31c907920ea369c31d50799b1218dc6e781e71f3618d402a8cb90c7e41e468d8da70c753b5e6c48ed7190a2eac26384c50a4242a25d5d00d0c6d3b5e76b8dcf0c6d3b5e6c48f9b0c6a08f465c863f00aa079c76b8d891f3618d402a823d03ce43bc0848bab098e131460d90d9020e43925d5d00d0c6d3b5e31d8f7b17f63b5c68d8d7b21b241f47bf8bab20a1404e7fc90129847308c6ea864e9f373e6c7058fad1ada3d8459c90e30c763cb47af8cff197218fc31b83df08c616f461e909b211218e415985cd211e193c6818b25080a2c9c67680df17da307c7084d039a0635242ae8f169f3732e46c4863708c618fc79d8f9b212e41f42908e1f1daa3fe48154f9ba16a374c31d4a9d9e7608e40f38a9d1f36418a6c4c63915d232e431f8d891d7e36d4764803f0cce00f401c8ea91c16151c6e0824316fa436431d8ecd2012376a754cea9187e18dc5748d891d7e01544ba8985103e32e431f8db5007e1ebc5da8039007a21841ef89a512822acc85d85bd12562a9c26384c519b2090c8538c1b13c63a047068ffd16b23bc41118bef1c963aec5e688310c7621dc6eb88a118a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800000000004000800000000000001000a020000028100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800000000004000800000000000001000a020000028100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800000000004000800000000000001000a020000028100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 51, 53, 77, 85, 87, 100, 159, 174, 219, 226, 229, 235, 250] 0x40008240800000000004000800000000000001000a020000028100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
