import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e634c59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba16c2684b)) (.fork (leaf 0x1762bc568ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19231c62889)) (.fork (leaf 0xd619431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x5d03a)) (.fork (leaf 0x17e2844f81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b472865)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb6565234)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c578a7)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e234466851)) (.fork (leaf 0x1d21c434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b61742d84b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c436831) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba56d236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1131a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xca58d240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee35c5b897)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xce18c23827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1540e815)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c72869)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842e851) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3544a855)) (.fork (leaf 0xda1ac3282d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x140850))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a62cc49883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x79072)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43b869) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb8569236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xc21742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2844e895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11318f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x122894)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6985b)) (.fork (leaf 0xde19c2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac32863)) (.fork (leaf 0x1622b45582d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a23346584d)) (.fork (leaf 0xea19431845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x12622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbd5732e4)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c632c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee39c6b8c7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635469853)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742d855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233464851)) (.fork (leaf 0xde19c23827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc4d82302)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c32863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x87)) (.fork (leaf 0x14227c4b88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4561234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x106605262))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1942a845)) (.fork (leaf 0x1d22c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x123896)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10a16d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232463889)) (.fork (leaf 0xe619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x72064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11b806)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d439855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45689d)) (.fork (leaf 0xbe16c2581b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc4087f)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3344684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x19222424809)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1d239c728e3)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x11018f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x10f1ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12c828))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19631c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1da394668c5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3345686d)) (.fork (leaf 0x13e2444788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcb58f240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec4e89b)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1bc33827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a473869)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb355f2bc)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb956b236)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b452825) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2d44e895)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x1141a1) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c728c9)) (.fork (leaf 0x19226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb155b2b4)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b435865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd159b244)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1b634c6585b)) (.fork (leaf 0x108a0f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346588d)) (.fork (leaf 0xea1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1141fb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x114a27)) (.fork (leaf 0x13e23c4580f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d239c64869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11f88e)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5702e)) (.fork (leaf 0x14227c4781f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239462865)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb5563234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd4da2246)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee35c4b857)) (.fork (leaf 0x10216d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6704e)) (.fork (leaf 0x1be2844f81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d439865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b61742d81b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021c428831) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f44087d)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x15222414809)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xced96242)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x133836))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1b23542c855)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61cc35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3b86f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0x128820))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x115623444))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b635469853)) (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x111197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c4e89b)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13623445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10218428821) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33857) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd259d338)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742a84d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17627c4e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3345688d)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63dc79873)) (.fork (leaf 0x11518f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd0d9a244)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1cc32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba334658c5)) (.fork (leaf 0xca18c22825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3a473867)) (.fork (leaf 0x14622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ba36c668cb)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d84d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394568a5)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234466891)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f80e)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0xce19431843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x5602c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb4d62234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43284d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22e454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x102145) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43b875) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x112a23)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b617c2d81b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2b44e88d)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc7e881)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc728e3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122814)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21642b819) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20238440861)) (.fork (leaf 0x1161ab) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b63346588b)) (.fork (leaf 0x101163) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbcd722e2)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2582b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2444788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec4f89b)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0xd619c32863) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11a804)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda19426845)) (.fork (leaf 0x1722c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16224446889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x123816)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63746d8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762bc5588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4781f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045e8b1)) (.fork (leaf 0xc217c2d84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b43582b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7a0d416825)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d89d)) (.fork (leaf 0xe618c29833) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba3544e895)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x15629451883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32462845)) (.fork (leaf 0x1021842e859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f470881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1aa3144a855)) (.fork (leaf 0xda1ac3284d) (leaf 0x131832))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd1d9c244)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c436851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3346584d)) (.fork (leaf 0xda19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce39471863)) (.fork (leaf 0xea1942a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742d855) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13583a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2444688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5b036)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b225cc81f066112de4398a1b131512d61488a80896720ec40444ad91ce09ea249ca8306da2bf41b4436d86da2a0a243c2df0b19050e0a186cd15090a6e54082cb05350cc649b86570cd90cae198832b04e9121615c87830d7e1aea23cca21140911ce0fe829a88e3104c207828488df10442b6840288db074453e446b949628644e98a5e88c3282c5b18a0688a3259c4b4827a889b25244a68a948893241c22443b387660ed413a444992120a2a21dc871085326b44c643af87620ebc13a4427890625945424425873e0e6c13a433b866e0cea20ec37306f20a1220ccf111e410c161828d8c87fb0c146c543f7860a36221fac3051b0d0fc61828d8485c70b8c65043eb85c6327a1f4c2e319390f9e1718c9a87cb0b8c64c42e785ce324a1f1c2e719210f5e1738c8e87ab0b9c64643d385ce322a174c2e918e90f3e1748c72878f0ba463843c385d231ba1dbc2e918d90e8e0058c6487330c74608438f863a303a1c6c31d18190d7e18e8c0a86bb0bbc5f74307860e2f7a1adc30717b90c2e1858bd0863f0c2c5e742eb97820c7c1758bb286b30c7c5d74355812e0d4623180fc86930cbc271433b887a10b219ac3ab04e90ca6541850d06320d92193c75b0d8a1c9a192c86d135a224a056c0ad04e90c8e158861711a2182a18dcd9f1b420c3e18d8a82860b36040008d8285f3073453e415994ee055c0ac404781fa011c08142ed97ce021c5f442e998d20ae463542e7990e32240abc6e514fa055c53f42e598ee2b4c63c418b994632940bec17d031629ec3828a7c85c732541648c96819719640658a8081db31546298acb1855039e0738c3e8017002c6278c3f02ea002c18b831d189e03b46008c111846002c18e82ef189e03b46288c37187230ac60f8c0f06462ffa0bacc151592305a076cc3f17ee2aec5fc400b864a03b418e8c13062e30141878bf5060e2f940ba82e505ce0ba417682e300163c7c78e8b748017002c5c142e385c62e42176c2f917350ba61768ba885cf0ba45dc42e585ca2f220bac30517ad03b618e831705de0c1c1858c271852305460b8c111802300c5fb8bf117be2f4407682eb05ce2ec45d98bad174205d45cf40ed978203b45dd4325863a0c5c1778c3b187a30ac1908c231822300c191cbef17ce2acc5f44321985630545618c16863f0c7c5ce82a9173d0c7e1738ba0863b301c15d8c08862f0bbc1878bf285df0c5c18e82ef05d60b9c5e18bc5177a2ec45d98bad174205ac5cf431d86162f4a18bc30717c10c3e187830b060a2f52187c30717c50c2e5e5800317990c1e5ec82b117b50c1617282ef178d0b9617482e5176d0ba617682e9174d0bb617c82ed17310be617c83051e3a3c6c5b9430580162e0217cc2e3171d0bbe17282eb17690b9617482e517490ba617682e9172d0bb617682ef1e363c645b842ef80162dfa176c2e317190bae17282e717450b9617482e517290ba617482eb1e323c5c5b742eb80162df2174c2e317150b9e1728b9305ce0ba478a8f1316d50ba60058b7885cf0b8c5c342e585ca0b9c78b8f1516d90b9e0058b7a85cb2e24171ca771709002e5398b7680130024592800a85c30024591800a85bf0024590800a85bb002458f800a85b7002458b800a800f0024579800a800b001455280068593001455180068577001455080068007001454f80068003000454e80028573000454d80028563000454c80028553000454b8002851729e453a8a90850b29dc5398a8e84f729d453c8a8c84eb29cc53b8a8a84b7002c537800884b3298c005425794c2002a12ac9df0015093e4488006849b223c003424b9116001a124c889000d08d6443800684672214003422f9106001a115c881000d08a642b8002843f214c001421d90a2000a106c6f9000d07b637a800683d71bc400341e78dd6001a0f2c6b90005072e35b800283731ac400141b78c7a001a0dac609000506be3028002834317fc003419d8bfa001a0ccc5fb000d065e2fc8006832b17d400341878be2001a0c1c5ed000d05e62dc800282eb16cc001416b8b62000a0b3c0070b5e00120b2c0070b5a00120b1c0070b5600120b0c0070b5200120afc0070b4e00120aec0070b4a00120a6c0030b4600020a4c0030b4200020a2c0030b3e0002096c0030b3a0002095c0030b360002094c0030b320002093c52300110496290800882470c9c0024121864a001208fc3210009047618f800482370c74002410b85de000207dc2ed000103e6175800081ef0ba400040f585ce0002079c2dd001103be0b3800481d3058400240e382be0012069c15d000902ce0968000815b04ac00040ab82520002054c1270001029e0928000814b048c00040a382420002050c0ad0009027e0558004813b02a4002409b814e001203ac0a5000901ce051800480e30284002406f813e0012036c09d000901ae04d800480d301d4000406780de0012032c06d0009018e035800480c301a4002405180ce0012026c065000901260318004808f0184002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16f20a0c141028629ea173c8d1119a09ea172c1011572041a171c411081a2a4a0c5cdf1071637ca005c2e50bda0b8c1738307190a0ba41ae818b00160bbc18b831d18ca314c6338c1506420e8c60b8c550cce2fa21d1cbef18060e8c60a8c5301ca2fda1d1cc1117fe303c6128c3701ce312a0c5c18b183e0e8c0768c3286bb0e8c076835d186e31340058c668bdb060465742e5998633042f68cb105ca32ca2f6c30719020f8c1f583cf830232b2183c3cf0bda0e34626830706ba30e22f6cc63071a311c61f8c6118aa2b34629438d860e30d4619832106170bac60d430785d6062c61042eb871a17b42f78307061617ac17545ef85da2fb22f6c09917f917ae5dd805f177917a66b980071ae9179e6d680051b5d17965418dbb068a36f22f1ce6508ce398a2f0c5e1150a3adc4e78eb48bc33ad42138eb68a1314247708a1f1dbd14262848a8487333c041708f02871f3c240048f0a86bb062c612839901320c5c600418b871e062c176835c831702645ff418199460604651818b15021c2c652418194f632940c08a8684bb097453f409997ee02645fc41d198a6315435486a30515073603e807681a729f40e680d303a112ae23f82fb0955177e49b85cd112a22a22eec311067e0bc22ecc8cf0b5117562e387288b77191c324827a8b6b29fc2c085b50b7329fc27985b7811e0a122daca7f029e14122d9ca0316be282a19ac3a7066909961328a7e86932a1c28683488b63287c542411f87fe047c20245af8e4a29ea0bec17d0e162a022d6c697051516ae0ff820104e916a650d89591419169e41082b514f5169655a82408b4709ac09d824285232a041098191058a0a422d0c20100ed167e54284f108fe128a2cec491091e09d22cdc4eb09ee2a4a2ccca8306d62aac1b745979172230c145458b8a9a11f42a0453f93162a12282c26b04c513ce12e826101c61316136828489831a943538a94895b26bc4d589a9135a0a2c34f86a11529129e74d89b11d3911d611e8aaf0481109e2798a8686d32a1c2708b0709b5017e02f8a8283db15dc28241d3884e136a0d7c4270ae503ce53e8a830a86145428d8365039a0474069828480c323a4256404d95021c1c3c988068073225413d40379dce161477440339502207c0194035903e201a019ca810e02192c41d84e880572b5c0e94025804a29fa014c369150500962c58027004a01342538459020a00ac01984c5006a00a401c8a7b00c211cc541836d09260da44ed830f006e1b6410681ed1366274c4ea8a8709b6109c4ce858d0cde19342a840378056116403080250b160db42498a8306d2276c0198039004e01342538105098a00a401a8a7b08e6000c01b89c713a6275454384db0a22109c29f828b061e131407984c50b1a149454082c5052903ce4d389b701e61a6434d8a950a6a1542079c4730cde19342a8403788b200942c58027009a129c0828029150e00dc41d8849052900de01a8029009a009c01280330072129c0158003006e1164082858b150601841b482a914f611cc26284cb098212f40a1853f0516141c28880f3098a11cc265808708a225642138647035e2a1426d866f0b12157c276869b03fa08ec11e829f04de2a4c206843908e914d64a885348b27337c67a425b9a5209c469540f3806e00d453d80250056018422c849315060da44ed8039004e00cc26285290b2e0db418789a70b0a08340ab802908e612f402684a7020a0aa426580110b32096c1708593166603cc27e855081e715ec2c481fd04be0974079826f1526103421c84748b3316342c945978ec222dc4f0459394f611cc262866f0c9a154229fc53f0995163634c869b0a5d162e53e845900c200ac0128543150d16265408701101d161e54384890a1a15ca2c1c9db09b115ee0d781b904f50a4e1498a808af31b0435d4535908e14d226cca8709b22c6426e4523950e1434291457389b22a1a16ecec905ba3b2a239c81f105a11cc5408aeb052515ae360827a8acf2a0416184d28acb38ec20a8e3c8ac33a6c74e89bd137e0a2a267c81f099d156655b81008aab281c5a98a0c8983131430c84c10aa310bc585842a899b1334543454b9c2a389a16dce6d05b639ba29dceeb0a7515261d4842a8a7f06dc337864d0a7d151e540865714ae202a2a1ca830a2a0da229fc391085514f646e88e508550b7e16f8ef48a770b7c7794539935626a454a45378c9a19ba242c6ff0dbe121229aca5114c914be5198a2d152914a6125824d114d130630984c0852b2a0414a8ae70969149640f864b0cdd135e115822f114d0c0e18184d68a4711dc26c44d790ee2a120f5ca7b0e4a07ac39141ed83da29ea106c99f16d2268a0f6c20d03da1c8225dc4bb09ae133c26545218ef61aea28fc51b150d14761ee8af907bd146e53e851508d912fe74d84bf1d39143e53d87330e7a1c92284cedf0ac23b82282c2030a810b7e77782df1de113f644a88e710be217227ac7950f2609ea268c8e309a113a64048b53101d135e40f864b0cd91356328866c89a72a0410b84b4897724dc25d44d191c209ea0ebc1d714f9133e540882d04160a4a266c9cd13aa2a1423e84da899719b4599866a898b251c49b842e88e72a044168472898329ec25e86bf0d8a09ec145889510be22a225eca7b0e462d1439044a7812e29fa252c4a515f2129a25dc947073a)) (q (ReplayFast.packedGroup 6 0x379a2dec5bd0bc917766978d448b1f34bc6a543e587ca3462290cd031a3114266818d1e87a70f4c67a440d996e33420c0c18119950fc665b8cca87870f0c33c8e1c87870d643338e0e86b30d642f48df886b30c6c2f38de286370c6c1ac83c307e2365a18dc31b1b9d0d6620683590cc63572206c40d0cb2351a206c40d0c9234c2206c3e50bd6346a1f2c3e50bc234121f2c3d30bba33da1e9c32b07ca3382195c18107a633320c0c3b7030232e2018c189150205c40c7840d14f50036007800d0552016419580308a071d940f885ec88331c344ae82b90dbe1b0c29043fd8b1e140a175c2eb0d090bb61758c4305da106462d43b785d60edc1fe8c4485bb0b7428445e38bc6142236ece991d4d1b6e74b8ea68daf3a6475246d59d2e3a92369ce7f1d191b4673f8e8a8d9f39541fa46cd9c6e392235ece391c8d1aee71b8e468d73385471446b79c2e38a235acded1c051ace6f78e028d6337bc70246af87ce3762182cd5106091ab66a983048d57349469d46919a4e34f2345ccfd1a1d002e0058cec8d13002c675468598860eda175c68505d63072342cc1918610e3e77c838e87d73bdc1c743e39df23bf21e7cef71df902e605c8cd4863f02e4669400b8172002c66b4307863e32ea05cc685079e0fac1f180b9060e320a342c31f197d19f618f8cbc871f3bec1c742df9dda0b7a284cedb0a1117f676b85fc85bb3acc16e45e39d620b721fbceaf07ed0fd673083f487d3397c1f442db9cba0b6c2f18e6685b70b6c73846799c16199e6fa85e99bbe179e18d8dca87cf36741f343d79b360f5a1eacd9907a917966ca83c286370fc42f285e71b260c6c6d145e78bce36c22f2c5e51b7d0c166b1830486bf35841af435b9abe0d6a2decd5b06b10fc633183f10bd235642de8d688bd317a46bb46639a86196669686499a2e17ae68085e199e6177666e83e599920f4e0c08cb4876f31641764181883206041f283d318f6315c1db41818302329a20ccc4107fb30646164099975a02621cccbab01310e3e1fe838f07323c1a1c7c38f1e1d0ff620c83fd07323c121fec38f1e190b7616e8ec70bc23af216ec2dd1da10fde1fb8ec50bc23aea1fbc2dd1d9d0fd61fa85e31cd50fd616d8e7487d30fa42f18e6887d30b6c73943e787ce0fa418d8daa87d3179c6dc43e78bca371a1ebc3d707ce0c6c6d443e78bce36da1ebc5e51b890f561ea83d70636369a1ebc5e71b690f562f28dc287870f0c1ea831b1b490f562f38db2878717946e04305860a0f0c2de8d70878717a46bf435f87fa0d7c2de8d6e86bf17a46be435b87ee0d6c2de8d6c86b717a46bd435987ea0d642de8d6a86b317a46bc431f863e0fa405c8c7f07ad0c7e0c08caa85db0bb41f383d5078631f2176c181195102661af809905da0d6c18f83590bd5120e241895f150913ce75f83a31d8113762798a7e815b2a1c52b8a8109ba138c0c980ac8b430ac404885a0825f0ae40c28151025d01de158807b00ed1046540883b0821175600085dc8b4b29ec3af85d48b4709ac09d85a50b4515e615c85788a6b0ac404a80768a0b0ac42d044c194fe052c28244ad935226ac26084ac8013002429a44fd800213f2193c32714f50c960028324839b03041588093072e08240e645958a22002422d85948c8f102455c8402835719bc5978674835329ec0d48acf035515662ac8104894b1294542448592d21212274c4e9150102be15d80ae8c8b1ca453d464380022172320c98d1509164617085908c7f202c5404601900e2a02178c00105e1000e00186008947128c542463d857204ba31dc2b100ed18e61548030895312a454244a189422a120b4c2c902d1073e0e78a7c834b069453d41ad835a29ea26dc4db150d137e26f8a868c6f1374543425f84be29fa130c26114fd098e1318a7e86cf0d9c541463589c62a1a319c98f150918c64c88a848c5f1c8453d462d8e4e29ea314c72314f5189e4c98a848c4b0b8452f436f86de2a0a311c365150518860048a648c17203454045fb93122a1214bc29715010a6614c8a808ba70ac430543c7901e2a021c6c80915010c2e4028a8082eb00242ca4045808a174c53d40b9878e02e462e80ed18a6315462f869d187e310c617830b182a032c60b40b98bf60e3461f81750bf602e41858c3118320d7c04c82ed06b60c7c2f5835917562a9c5d64175985630bc0ba830a8173305405c8c168c3b07f430bc2c50539184654088071692202a307ca81103e01320d3c1a714f50d1e19f834704e9183606380c304e9111e2238931085d182653e818502a20be2292c5cd0a49181e168805701f9181666c876319b512de25b8a848c07120413a45ff80121652270c4e1150d17ae2f58bbe871b0e3462345098a123b922fec5091dc517ee1c68c4885db0bb45f5409981322fea2fcca7f012e0b4412e45f7819a08242f945f5847e2b54121437b9be20dec6f945f385620e7c0e645f1859e119c34880fe8bdf011c14245ed8ed207e41458005050916f66b382cf1ac9145e69c8d1d1a29113e2158ac1086910463308804881b206440343a38a2e2a0a1c5c0c9053907560ea8a7c86d729fc04b858104b90d7621c844f08690c8628a817109c90b662e288a8859f0b3c16c883f14f90b3e1678a80863b05ec1494317832a067445342ef86d62a0a174ca8508fa13bc25141438552) (q (ReplayFast.packedGroup 6 0x27243124837810e08f241acaf507b917b628a85ec906703f455f80fe905f2a0433288088807101457d840290530c34142403595021c4c01a4809825a04a44048a80904b01742a14807900e2a12410c30f063220564d38b411341204e04b84048fff29f43ff8067950629f402a85150052019c28d480f950a286c4ac8806901b206c30f866c901700a41b683a3061e2672404c8190e261802403c6411676189a402c09714fd200e3e28a7e900321fc321426392c21bd212fca7f04c62adc12f47ff80ba03ca37ac8950de907de0be84de83e707cc0fb82e28ffb0b4453f47fb84f6114443f88950c851fe616882f88973173425c47f392b228dc50747f1812e03fa3ebc10100da03f23dbc947072210d20fcc391017e11543db41f199b2336c0f881f905091f16231809707fd16b634a85ac8f870e542a983d88967198425943c78192032c1e347738cb21bd225fca810cae295c30843998ee60e6425f4773950a0e6474a86dd0fae1dca367c64b078d1abe1cc87728cfb1f0c36742db8f860b6a279c4f30cf916f63cb85bc87ab1e5c1ea43d78f2e0f5a1e1c7970d5d0c7e279831e860f13cc18340b989e602e204cc0990f2e13cc1e18e2c86370264279879706350f96279809907c90d6604c84f30f2e0d647064181813213cc0c043d389e602641e9432b89e6026419543b789e602641db40ed89e60264076468b80161a2a2f1c3990bc50b761cc82dc87ef0e641fb46d38f8a1b4a368c7c50da10fa63e183e887eb1f0c72b83f48fdf1f1473d47ed8f8a39f2327c64f0ca609ea285c9450c49117e2be850b08be0b540ba415382a618f2028c1a700a206b23f5c301087a0e441ec47e982fa29ec0bd8a868fcf06440c982748fbf096c69b45a594f616942e3875f0fbd1f9622a842a8fc7235446b827a8f4b286c3d247e194f619143efcb3b0b5d073e0e78adf03ad106e5438515031a15ca20bc41708362a4a199c333067209d23eecc550d3a314a176ce190aca0bb23edc9590dd618c2344c6590d1209ea3ecca8103120b0c14c47d7894e3a823eac87105151f4e41386288fa30264279832b0b260f4c3028cc686ef136c58e863686eb0dd41bb8a928f9f2a1c27c817109bd1f366ee8a831bfe38043e5c37b1bca1f266e48dd08f7f14545434689950a286c434853e801713cc34487c9198a1f1c3df800a8f930c7c00547c783c632c23e2ca871cee120c73c44f398ee050463c439989e62a1a04cc0990ba20e623e1ce5b128e39623e0ceff071d1efe18380b88cbf197c2ed870a8f7b181465947bb809e009431c47b990be21ec32147a98f5226923dbc441086d1d8e34b85c90ec61a6e596866e8d331a6434d8a948f6b209c2e684ca8f672a040c482cb0529109e4e784268f5b29ec4e686cb0979109e2138a848f570bec0ce424991560924454419d86260bc20cbc19d032e19aa3d4c23513391e9e1a0844f88aa113a3d2c959140d1e463c888b08d8b0e04142432794f61d6c3628327165619123c0ca8105861e023d1c75b051512fe74a86dd0ee63a8475184bf1d1e3a420f7ccd903de336a2adcce319ca181466383f089f713ec2ad859085db387c175ce2f1c8103b617580ed05d91e866e88de48ed733643b58cda83c733640f18cda8f3b0aa413a479b812e03f22a7c54f0a810d0e1a1833d04e9084e109821504e91e6666c876519b51e5e6c783031b211e4659588ae8f1f05f453d478d859603f23c5ce331c891e2654383410e811e1e54082cb0f03062425a47798a1a18d218ac31505e1134e16284d28eef05a414247759d263a823b9c5e307ee0b7c2fe83cf0a760faa3b8c431160a10b237fc6ff0e0609ea3b6cd071a391b963728a868ba7184c2e94767950212d456d82968343172c45581a10b5d16fe2df81428ec7172434b86728eb32a1c0bd8757950e13c41b4475589e20c823a0c741150d1d4e2e689cd11511d4631585d28e9f25042e6861f104e19b23a3ca87031215ca3a0c1890e5314542b945b1903e1ca22b1c5630b611cf606482c501f91cee0ce81970cdd1be654286eb0df11ce640c8588817b02ec05e82748e67097c56b82608e5f09ec39081428e531c04408440f85fe103c1f0430b8e2205ec185472786162d1c31f47258b86050a2d3c5a7054618fa391ca7f04d6052c37347218e1e1c3413d471f82ee09d238cc4ad0dd6171c0d5471788b202dc21b471585860a72389c7090e0e09ea385c5c5028501ee1d580bb00f51c1653f826d011e097a282c60d0a091bf630d86950ce11bee33089330c361a5440f86708df32a14313863110da1b2414546f792b6257413d46f590ce190a379c18902e229ec40c817d078d1bc627786e48ddf15dc2c28a028ddb09d42d5812e8dd726b44d7828a8dd306240b88a7b02fa00d2373ca7f04c62af4132402b94fa00ac236403d866e02f401e46e589b62b7c31a460388fe180a371c833102a13a201dc03b017a05bc31c421b8436086413a46e185f60bc236fc833102618fa342c1db03be11c20d2c1a515b2069a33cc1db03be0a12333c0c90a0b116421b407b812a01ec282403d807a063431c466386960d3413a465992c2258c13d46498aca3912235ca810e02206430542e1926a0b84414846a8bdb13bc19784de8bd7386c71845e99c3638b22f3cdf71c190c6e18d8de08bcb37346f045e19b9a) (ReplayFast.packedGroup 6 0xde426286e692ff2a0c28a83410c4525f67698e250d7a19f436a85e305be1f0429d85fd07ee3a847498843114639147198e351c56387c4648e1892f712043064979926e251c21a4977950203243c04975898a09921dbc3b7122330540658c168497342468e8910845708ac125881492e71fbc6f44971888210c605b843092df20f44ec862092db29fc0b2816112da20543758a85150e15dc102854e92db29fc43e8a83061e25ae2bb83a90f891df613a809507fd153e23e83a90a9d1dee3bd877d04f509e620e827906e91f7609f8177047601f437043b7876e03b43ee8c3e92cf170c44b8937115d2596543847d0eb1258e40f838c877f225c1df492d90161154496496189f218da4afc9a316b226921d9c185031a0eca022ca8105462a04105831c8087011402188ae92bb025c53f47258caa1c924abc3190b021f124aaca81103618424a9ca810efe18424a5c097080124f61ad8d331a9110061ff8b09080124d649a8a0285db0bb44434137826e128a49dc3d901360f821adc79706b516f63cb85bc86bf1e5c1af46ad8f2e1ab2182c79706090c6e3cb831a86b31e5c1ac4935969a283236ec64d126e24aa1ccce8f07ce3a4c1cc86dd1d0a1abc74184a71d41015e06380570c71218604b8860925f13c426f4071881201c41ff492d887a0e4421b492785461c5248fc42709e209242e68a7a923725042e6866c922f28844648a06922b0d04489c51509b11f366f587cc88f3233c23c478d80ba1e321d8ca5711ba280a03bc2110762024c03b48ff8abe08ea241c483150d176e2ed88fe8edf33643b78cda9223096c699490f933a2d944cf46c59be237cc0c586c48ef32a1c3bc8add0b0d24360a08959096d038e53f82c504c2038c12e490b848208f415a80870cd9242654384f902f60da204ec09d04c115e64b1857884d309bc1348a92920f29fc135814f04bd1e16541836f15560bba3c1c7830f0a09ea482cdf10b2e37ca46fca830a32017431146fd8dce09ac2dc46a591be2c9c37e469f8d3e1a942b047979aae0ad46aa40b98f2e02e44818cce817302e4673490399b2336c6638ae31989240670483ad1c0d23fe32987248647194419145fb8bf62d9429f48fd854603240bd861c91f3158c50d83dc84531c84114881482a707fc246815291eb2b9411c48f1874614344d245bf912e16fa3bcc4890ef11976542864116aa18c232dc65b0cba09ea441ca8300ba117431140a183c20774549406f850a13140418883014201bc05748ef88b2011a476c39108aa2192472ccb3081a29ec6718ce503c633141f84865865a2392269c4d31501190e43282e70c8523ae1d688e708551c560fe87149023192c408462d94f61d6c363862c91cb10f421a48df8c361a5433947d5950a286c37587db101e1b1c3ea48d984822ad412148d3950203243d948b79a5209fc69543df87be2ad41f0429395020a4c56282988927124c26c46918d22348468a4899950a287429f47ed9262233c49541b78cde06dc33646d38022005c19a831108aa0ffa368cdf1118237ca2f7c33508b2047c2f743f587ea1b4a1eac3f50da10d6e1ad83d4863f0c7c6734797817233a2369c7ed0da50f9e3f68e8885b70b6c71f8e4e87af0f5c3cb83e71bb520b61eb8dd68fdf0f5c6ea42db85b61fba1f4ce5307d1202e066889889270e8c54342b5856a20b453d43658926202a079ca83134a26844ed830f06c9019e03380f29123057c448477382921dca370c34704ea180c37047db8fb62a12344c68915091eae15280bf03121c52381c33d07361eaa367c941116d17b62f68a868cbf2a0441d86ce877f1c0c32f40f781ee03d41df84088e731ce454046df8dbe2a02371c6e315011bc650d8959140914d654383370de1138e1d184e2887710ec542419d867e0672131c8e704c50e4e23f839305f617520e7c1cf14f913ee10a80cd075614d2225c44b09f51c9e3938a808ab7156c206c4f3081923461c9840a8207022c08148cd82ae09941628a7e919728dc50648c794f6173425e89cd084e2a143018368918b288450448bf8916123413a48bb8efe281244dc5070a22226a45bc61f10e628ac47948ad919228dc3d2419d89160672451ce5107d122464488a84913f016c31c489b854e0a7c5494899819e09d2449c2490515224637586c90c81223e53f82c302a20992446c93d0a71041602c81049117117421b40c58182031413a487590e61d4a33ec67d0da10e161c288751525222619583d30b26078c662410782062aac083406f80d601bc11f48878fde393416d488594fa1cce3998a7e8143026c050823e910701cc04e823e8f4719c459386728ebf1d7c3d1488198aa044c629486f80e621ba43bca270c4921d66f883891be50e166f98df1070a2a0a1c4c389150521c6231805d020900e644b803890df027411e486394fa062441c4861858a040a1a2c3451505217e70483a11c0d217653d85cd105a18a203ac23b00ea090242dcd1d1a651f4e53d85cd0fa5131613584c490b30e742a9854090af2a14363853e90ab236c46f827a8b170e542bb858a90a72a0c1778afb00511b8618883930dc121464138848909f28dc2d4484d94fe0b14137856d012e0982425c2f706c5212649b85cd0cdd211e0608844896712cc5404845812618ea421c7ed1d0d20fe04b84029073145417c481d903a)))) (q (q (ReplayFast.packedGroup 6 0x14ec2fe8eab07ed07060e084f10c061b841148177046a0ba2225c17705d3137c31e815711e10ab653f877f04b608146778cff0d1634543558d3f060a0f0c1908df309e602e467d8d0b1a4234dc6a6835f0fde1acc5a98a0d009e392c1198e3d1dd205940b085611d1e29ec6588701103e17342ad838d19f203940388d490a420d6c2ee8dd10b7a1f342f08e131bf61adc708824f0fc23a0c755897c849f1cc439a87a88487030c0638a870282093c09c86e11505026e6e48a7f028625b43bf825b040a33bc67f868b1a2a1aac02780c91a7e0c141e18a871da60e4442f8e4b064237cc1198e3d01361e9c541409b985600cc1db8cb311ca13cc67c80b901ca01c467d8d490a42342c1ad85dd1a4237442de8d370bc235346fd835f1c221fbc35987cd1c261adc71286bd1bba179475585e71c42026a114c3210466205419289bd04522a120a1c0c9150102b64218e92809f2a1c115814314fe08141568321009e25b45068a57150224dc12180ad0c82249425240ad800a02b2121c427114e173453d84f103832a144d68626815b29ec2fa8242809f08cc1158143055a0c8453f86650c820c042af84ef009e050409c80ad038226f4254847d08fe283452b8a81058a031414a81cd0fcd070640a8a83045629fc119832102860ab4332864110fa0e4c0278139065e0c3c4b58a0d14ae24b454040ad935a27344ca404f845629fc119832102860ab43328a83015a26b419289cd061e21ec4ca81c10c82081452b8a81009e021415288fe809f295c5408a830c820e4c0dc832f09de081449b85cd1166225c491827b0af60ac433687e7056a013c26d41c189fa2832056c2330456050c53f8321055a199432083010abe13bc541832f05d2128c506848108fe295c4968a80809f11fc541832f09de157c0e0823b0482112c1bc807d0c0602b402785110a0e0db422982688ccb08140028a7b0bea13e41218a8116a628342a985bb09fa2a0a2ddca8506020ba227ec325061e21f44b5439982fe1c7a121ca7b02f60a8c02885a304850d962ee85bc83830014262806f03820902156c2ad0f0621ec27e42ad950e0c8454182a90efe2a041158967065e0ab4543836504562a0c1c9879f049d0d96543822b06ca12043cf824e86cb1dfc543822b06422a0c4b3832f125a2a02156c90914f61904277839306ca004c496409b846638f4774816502c215847478e351c8a228c1fa86d507321abc4438ea11c823a4c71788431c563a0c43e809a838f2a0416280c50ecd06d619783751526141c1b7414382860eb42dd8a870efe2a04541832f0559050e54385bb0456071c32081430b762a1c11581c70c820ae43c98a8115060cbc1c9892c828701840da89f711ce2a1c541832f0caa13bc37f8665123a207c2e082a902861cb41c981cd06c91cb61c687490e861ea2332c3ad150e2a0c19782ad15010d9630187e709b50ab621e8666838f08ac53d85f50b76237447389f7075a06d453f820502ca00140b084f9038e0ad415182ad05662a0427a87210f2619941c682cf012e2a0c19784630e5a0cbc332837900a6170c44b872f0e860d92396c4c509ba09942bf856d02ae0dd43d483a306de208437589bd150a0c042af84a0838f29ec27c85f5040a00142d1824300a205ec54084f50e422a0c53d84f90bea00142d1824300a205fc19781c70abe29ec2d187dd00a201ba0e3ca85135a170c44b8821038d090e26282850106090a0e3c6550286017c04b8463080e0db40e384708c832a144d688068beb050409f824e8b77239c190822b12ce24dc03084f503722a041278a87123a129645888af123e17445958a7b027e05ec15181a68853101c55e8408864308bc1268814849f10a454241c791720de44b340e599fe096c683885a80e3244453f820519de0014072859319b2336c3028ae314f633140f8888107a630fc0388a8681d72a0416280c90ecd026e4d6881480e329ec0fa81fb00e229fc04581f503f6081404d877f04da12940e382d501d6020c05785f50566105a0e3ca810c9629fc3bf826d1076022c102826502ae1ea439684e9056a020c2fa409b894a2a02038ca7f011629ec102822b150a26b440a8641061e21f443d814103722a0c23185bb01362a0c231808b038e1dfc54082ab072201c4203857f082d026e136832101360a8c03a8ab5048508ce119824f1029129647e8a7e8453180c252409b902a0c3c540883b16a608a450682b5075a090c04d840686430c8453f422995022d4c3ca84e904522832190c57707521f120e3c2050efe2a04162817b053107060b28161028204f432086eb150906f6213863681cb25b40e383b707e23314072830f15060174231897f150d03961db83f1198a2a1c40a816502c21bac5428a7f040a00144bb8b53141a0c841a2891d150624441db83f1198a081448a8171031206140e0818d037a29ec2128033187e1174195842b18aa314c072811512e90c861d6816502c220543758a85049a08ac541834108ba25e4457891f0b9a170c53d84f5064200044bd88ea92c7195c4b144938aee17e20e3c459076e0fc466281c700ba2a0a0e3ca83076e0fc4662832d02ca058453f81c7102a1bac542898302ae06f424987a8930708141688723065a1b9c136841d0a862a1a4c0c139025d071e1688205000a0c3c541845500ba0cb4441836d038e) (q (ReplayFast.packedGroup 6 0x17e622c85f890870d2c421866287d339041f445679502202c2b349838bce0fa24bec0b7111525ee15486f48b7f1c842df4977905a37a24b6ce4307d124464888904908b12442ce83af10891bd637b86f504f525ae306888a826b05dc09a48138aa60e540f645978b2e229a13ccddd1506374c13c8de51b920dec45745f98aee204a1f5c27b0dee1b0c29f4299950205ec0228ac505310f1653f82198aee08642fc43b987720f1420243cf879e0faa4a1ca810efe206c25f472d85a2025c22c872c853b031414e492d9282170c406465f9036197a493c0ed07e124566ff85f48f6f10f421646ad812218ea1c5c16d07151aae6e482788ccb38d472245e58c1a181a0faccd903ea336a13cc5e10cca37742f2427784f209dc1ba45038a0633622a4c4550a91190e44a814d0c850f5e49b87b6860b0c141eb43c38d5a0f0a1f1c30507850b7e16f83e2879f0b7c1e7455b8ab61aaa448c55b1c4917d62ad8e22863f0c7c2fa40b9817217d21afcd4f06bd163e672858e8f57161453f4773865a24b237ec6fd14fd145e0658516840b195c1024493892629fa04dc2030135176e38785da8e4b2454543470382c62242359c12d0ee516f60fe87aa892b120c24a40b1912e1c9203bc0b100ed11ee23d87028497092c53f43e587ca16f22d0c6b31d390406029811502010ce625686eb0c3608a210dc09101f905be19c816e811329fc22c80970112181c10d41c380fa1682044c45914fe0b4404b81c3092501e6044807890ef250c43b444b82da249a0b7c16f089523ce04180ae894b044c2524621947a1882218c3a908610ab669982ac84973454125444988921bac30d88f2906f0ad456788370cd9259e00284c48c3b032430e45938b46154c037430995061074142830906d90a6654082a304160a6201bc6bb1c6619f472288a31d1e2a1474084a7006d14262c985088bbb14840a9859287cb0f9412d85dc85d70bac1f446659bfa19924afc32d089d248e1c8843d0865247e58986ce923b315408a8c52853b0b2c14e47c1822e1f02488c2c90d8923ae47585bc9213074418d490188b2204a47fc2d101f910c622c843091e30f9c74942a185420a72475c7dd0bb906560ca866c91cb379445748bd85920a1245dc60d05b922e66a6835e9167338c2c7477d866a1df2281c50319b522be6fd866480ff1314142807f04712226168835490f70fc42c94865841e084413a485f8752113a42dca7f03fe17e60a885f8908718344224825847a2b3c11f47e58b2634223efc733023e13123eec5930a411f6e1c887d988e210223e8c58d03551b466f88df30da222f454a45f7812a17da2dbcdd31bc9091e6fd86651c3d0916122824707fd0e066f883811be5054e66c8cdb03e20aec0a944098812101418685b686b735241ad407980f218ea3e6c09701c5131e26384a08f83046454942f186220bc23bac30f06d91326061809301f900de36a88430eea00da1c5c2a304160e2a263c4c709920a122f3ce211c5e159472045d7812e20ca2dfc5d70b7d0c6e18d81e50bce1ea61bd8dc88f3f17942f34621907a18823cbc7230b711e1e04582848f070b1406484b4849f093c3af46978b8e1a5c0d54769841618023b3ca8101921e1a3b2c5ad03551d2606484d28dff331437f8a7c832b065433841c3838603f2396c11f09b90e2e165838a8dff060437f45178cae145a38fca8103fa1f6237fc5930f7a06d2364ca8502be058c36487da8d7316142bb85a882a71d943b4828a826b04d40a941c19a520704695463d826a18f235bc2bb05150cee1c8833a80970eb446787e4804b009402546b3936a26ec54a45fd8caa170c336453b8bfa14ea0dac1b512222222357c1b512221f4201bc0370d5d179e48085e68d57240435c454b9202152a04cc901122206d43cb8098863724440da831a87cb24440da83e4830324440c043d3922206d41e9432b92220caa076c91101d9164e0da85928d1706d4345400b836a002c67e8d1085bf00dc16f453b806e14ea332c9011c2117d60da8cfa8b1f06d467c455b9202384a025c04b0c71153e3368331019610aa28bc45d085510b62168ac7086913f622e80c9085512a636c89af12bd00fe13a860d007e0032252c08b01fd114e01f80c70019112e01f805686b3051c31e42e98c1a10aa16ec4590a9107960da8901122237741ac41b98372079429f42ad8b1e0d6a141ca1d117509fe46788c4848704fc47f4037806e29fa11acd230a2d08ae4128a82845319c45948674840b032c22e855083830a0c13f8284836b33bc0a18cf082c329fc68a8d210fbd050e1028a7e81cb20840da40718a2209a2027c39100e22a1c027845908560d045414071809e01c41c88a8308aa219204dc5770a9d01c648881430196217c1158dc912da2d4c3bf8d15150e026c61f80c7016e032406180ed185634fc12182ad045625b47698dc914fe0814541834103820c846f98a7f04b633fc1028cef09e602e467d8d0b1a4234dc6a6835f0fde37746f48dff0d161aac18283c30d66013c42f8e130d6e2a0c1a08e4b046638f41158ee902ca05842b08e8f084e08a443e82351c561aec03884270c82180c22586e080e332cc4728cf901ca01c46a4852106b617746e885bd1bca17946fd85e71c2238847128e351c5e391472088a3110e0fd41f386d51d263a8416e82df0f82) (ReplayFast.packedGroup 6 0x9940ec80630989038602e84810c1a037e4448a7e81471dfc52b847880ff29fc03f804b0146120407c89410a4a1a7406cc45500ba025c168860d021101fe02580a30936126424082c308aa29fc07c8483089214542de807b017a180c4df805b0f7618e44ef84c501be04c423a81430dde03843308727059e20ec28f859500fe0be406982af155e0adc06c8251050a02bc20b812710a5038622a84810799037e46788d711aa0eb43898433136e038406f40a38096120c18180f50096120c1818449150a286c40382c308aa29fc07c851500f626fc4d882f5119e17644d586b9132e050c3c9879507e6266405480a3113e09541a9863684ab1c1453f836f10a6046c14284c503661bf207ac81f0c96095407a88ec87e724c44e682d90de90bd61dd844e836706cc0b442c3809603e452b82c309021c940c6833505d10b0e52b804b09060c0c1618a570776113a161c81f0c9623b412ac8570b9a06aa122c455089e0cd402d8328837f1bc435c81430e6504c63bf8a21135503d654289d5101d012e53f845500961e8c02e888905a2132404b80ff103e032c07a412f90b61832091c4a5131903d6063851500ba277c16889410b9a19bc44184a5022a03d414281310c19012e28a89db048a14d41818a85101e26bc4d682c314fe2a141818449101e26c44ac83f3109e286c122804b0286115428a807b007a26d435c825500aa048c0a0853f084e137c0c281bf066a1022091c12f0245095653f8a85048a00f403d89591436115428a82550c690b0e40f864b0b5a17340d542558606145421383530a7e0dc40a080f50dd9091653f804b0efe050c22a8515048a165c53f804b0efe0a1c0a184550a2a01ec161805500b609d417a84c509ca0952161c2870a2a277c31180f5017a26fc13a84df0f76127c24e82c28b2f207c32589f9128217340d586a5125e196c02a87190b9a109c24f849d03d6165c50f471989be06ec37389e10989196e2e689410606214c4f285788b2f259c2d6457983d6165a272c49f093a11d2161c4c508e9095626f81bf03761b9a122c44900961e4c0a183f314fe0c0c542880f1436213c4ac89cd136212dc0a08245060623543f1865b0b8a26d440f8a0e848b16a435c8a33048a04bc22a851500f6048c31180f5139d091640f864b1282142c222412388aa015402d833504ea10243ef812301ea2b5c12281b3011e1dda025c51513b629fc1f98449060614542bc804b1356285c50982c3031213942de81af084e2bdc27885b3103e25042e68a330b5e149412a88a685870fcc40f860a84ab095434c407f93be27dc06982750f7601fa143c1ff1301037e06f823880971e241f9804b11aa193a03ac2750b562602025c44907e629fc4b485b30f560eb4464857908aa14545118189058613944f189b500961d5424f849d01960334143828f103e20442e6874f00ea102402a871894470fcc40f860a933301ec01e82748af311241f98303150a286c3788959141623543c48a85101e26642bc864f903e193a408c81f10210fce28a8a57083615cc0c2833507e5287e23a823d010e246a4e0c9c10d31283e42b81aa89cb062427249ff8c961ba4272464f8c9e18020f4c1e9050927e616782c313f127ee02a80288e3316bc39b8718918b1dfc46243cd87760f3417d80bd0865213e464884e90af17344a08a85143627344038857114e09342d642d9912e0b624fcc81f0c9613a24fbc0f50c4527ce142841d00aa0dc24f8c0bd088610da497c171125d27be0be84d893d3187c25c49e5884e18d24dfc18d137d278e21384de8503055c3a282f884fb0a0413e828493bb052c13349bb8d8218a23d1c05d05a2277238cc9bb030a019a098c1310dd9111e75583f6839f07a40e744458e3212b430d87a287e7145422e8883085603d406189ce871300e43a942ef885e111c22288a70a020e2401441218236048417743ed87e60fb4311496182e225823bdc8190ef61802091c0230245278608d812106dd277e08d812106e126ee4dd862293bb118c2eb49db82fa15ca4e7c515083626fc2b94409898216e4091c1230811227e02a853186f2214a224c89f0a62273c32b8933119e207c18180f908fa1244542880f143626bc53f89d513a6117402e860d089215642e386a90355273e44f85310cae207c1a085150e8215cc31a817d09d20b3c53f89db084e195c40f86fb0d2e273c3ea49db88ba017410d80f51105275632b881f0df61a5c37549d380ba15dc444809713a31b4c306421b831a061413a860d043514c61a089d101f214c424882e893a30d0428a8573030a0ecc22e842b0c1a03d444142e988ba0ba24e7c09b14fd26fe0c28274807b016c01e489f913e29fa4dec455086d227e1a0820301362a144e680851026120c07c85310922149c25b80bd02821b2c11d845500f610dc2ce80e1031a227a4ddc0f504ea063403349b78efe206430549b5919e0eb422749ab94122da4502460b8c022cdc30540898c1a02224cfc81b1327195c30049919a660d7a4c7c9b1062a269a496c6531259263608a8284870b0edc1c2427f94ae09fa1d1c3a3150d262e6ff855a870b103445940078da2001c1c2433d867a0bc24c4c6c505762412472ca831bba0dec4724985884a1eda03cc07904e90e3e327895486970d2c23f84da85bf0b7c1c745f9875217e242cc20310b1))) (q (ReplayFast.packedGroup 6 0xb64220839108590bc6275863685b3295c16c80cb05e22a1c1a08a8285e311642a842d9850e0adc5298a4d15062504542887314f629f454381710a2a0d044b085730c6e120c213862706721cec2e488a6856f29ec53e8a8702e21c9454142af8b423a6a048c09111fd0a1e53d8a7d150e05c450d8a850e4a2a0a02bc2750cc6015a03ac60300e907c65418367160e0db20f7c07d0c7507a666c8cdb03e229ec3028a7d03de07a2140ca7b056a04fc0d342798f5629fc04b811e84cb050c3bf882484ab0e4428241cf946e0ec20ddc1df00aa00aa093c3410409026667f8a7f1a2a096c04c40f58b961f82006c3410019038638989b6809713d4377400d801a14544f781cf0376012c0e787a314fd012e00680e1103e117402e804b123617344a0861b035603d43fe845d00ba132428a8127137e1382070c47f01c103d621384ef09e207ac2d78199051621ac07a41cf84aa29fc0e7800d0902207c0dd85cd03561a7423f80d884ab012c0938a7f039e003414381bb103e17340d5869d01b107de01c86dc83cf185448d41cf839e29fc006807b08fe26fc58c85150c6d073e53f804b024e01ec4e741bf907616c20ddc0cb0c9601744448a7e8367251c21640e981de03a40ec40db88b615c42ff407f903e264a02dc6570dd100f616782808077052c0e7400d950a00ec00680db007a120c02d8a85103e0bbc0068a1b0076145403f8a05141a050c3ca8a7f0b0a06ec0df89f90e4606cc186889f0b7106ce01e848300fe06ca06dc05d103e016c28a845d03ce29fc44480970196032430781f700ba29fc168809701fe1e8c46b88d50fc6036c2e0872303561294091841d04f107de35c885b13a1079e02d884e837f28b4519864b103e2a1438482af138a1c743e841bb94fe0b440068a851436016c01e848300fe29fc2de8033141a161450281430076145439181bb061a0c442dc899900aa18220ddc03d090606cc03fc81f0c9600ec1d688cf12be1a5c22a8a85139a06fa01ec64b00b62a1440f82ef001a145401e869700fe25642d486f1146628b43ca81bb03ce17040d586950b1a27143ea41e78c96207c54284f50f1221a4371880f111a11120ddc70903ee109c157407f903e192c01e8697001a00ec02d8515075a235c46a871308aa06ec187831900fe27b44ff8427037d01fe5428959103e192c34b8a1b0b6613d42e081ab0d2a1f543758b3b13421f3c21d864503ce01fa0ddc05b11ae23543898a7f13f2192c06d872308aa207c01e86970076145412a8a7f057609b43ea86e7084e137c0dd897e84ab04bc4f941bf85ea1f5206dc14303fa00d201ec03b009600f453f807b01b506ce542800d1436016c502814314fe115401d851510e6273425b880f113e25fc0978141136213140df808f13e61c8c0a581b2824f0e9c19e40db950a25644e680db096e0e9c09340db950a273406d412f86e604ba05dc0c504c9003605d803b001a123c24888bb00ba14541d4896b04aa214c1ab8636801b00ec0068353103e016c025851513b60adc02e83a905e229fc24982d911110d4e54280bb103e00ec325869708aa0ea417a89cd0fa90bd637d843d08690bbe4e5887685b30544306400d8a2a032c32b851708ba0ecc1da842f0ae6167400683610c6d0ade0a1876884f30c341b840bb807602ec247849104f102ee01d804b08aa0ea4221843705e202ec4e7427988aa0ea44f842778026005c13c418b86e60de40c5403b950a21cc4e6803b103e25042e688a704ee0174231822b11861f5453f81b70196222213cc491139d09de54289cd10e600ec4a085cd114e207c32581b70e761f5206dca8505e2243437640bd898a0e0c134407782e219e40ec403b950a273401d893110e60b6402d827704f211541d4848f092202f421b8077137e167402b80db01b229fa13bc9b504ed09e654289cd007624c443982d900b609e402583a905e201dc4e74279936a09de54288730bb21bc44078959132e190c27a42658fae019a122c6c1007100ee54289cd10e6016c28a885f089e0eb41d383ab143626fc1328483141a29fc3d5803b091a091201dc63710b600ea132c44f074e0eac4e742518e2626ea0c5c27d04ed04be186836e821722bc13c8381031607041b240df85a2182202dc515068209445a98265075a016c15b810b075626fc26c8637150a109c3d287ab01be207c32586970faa250435240df825e037a15bc2650682145420d8573030a0cd2157c64b150a286c40f8707056e1c4a02dc265055e094452b8b5300b61c94240818d0669037e02e80de858700cc663405b8216120c1d683410a2a2a1450d87a5139a21cc53f880707561eac4cd89bf0c6e216c01dc10b075626fc22a83410a2a02f419a8999092a016c31c803b092e173c1fe82ee855f09941a08515083615cc0c2833484cb294c5268a570682099440f8517055e1174216842b128e030c0638603150a1114439880e856f1a2443486c70e36201c03f89c103550abe1a085150ae6061452b804b067a0ba2132ca570682113a12ac48f092218340c68865108a021c25c425194ae0d0402583a90a92030c063859d067a273a10dc94110e9049e0a086ec8213109c31a40f9861e220a07ac5790a8501fe40f876480970d0428a807f08c601744ef804b01f2118c02e851514fe025c168888901fe086c30680a90166) (q (ReplayFast.packedGroup 6 0x105e00e830d0d2d07ee0fd841685e3141c17842d585aa05d21bfc37f06f9150e44b85da823b2a0c24b834108ba017408e85428f472a0427a8360867f2a0c188833f0c451e3e53e8cc50c0a1d923c6c16111710e9e1d385ae8ee3251c3b842bd82e220e2150c2bd05411df627a81be83bf1d8c0ef425d88e209741424409881214820eac1d514f91dee40b882315291de602f80288b8329ec2e087e08eef23741d689568d631ac46ee8de88edf017428a8622875f118c04b8311075d0fc61db83f081bb037417242238cae25520aaca7d02aa1fe2110ca8510da26b431941a78442088c0d3476b895a11d23b4c881123a22f40e84765999e22ca319c63315091d563e68a7e8ea325640e747498b2e1c5a39dca1d12b2076a396c341150d1cae47e8a7e8a6f16b429b45fb8bf62a1238ec45910c11c6e3a48a808e33348469b46618ede1982389c59d102516161c885848e1724cc372c61f0ced1a564118a4d0a1512be2d686e4864b0d04314423389060e8c25789a683b71eac2bb8a0a83ab052c0ed81d483bf147c34a86e483b321f411983210649015602a81df03b11b9640d86e486b30d6453d4587950e0d042c344a9895229f232dc27b0072196a382c86d05151bfe3c981ce8c67189c59e86328dfb1b2c39546fb8906073a377c4270df11bb622a87da8dcb186411446e394f61c4c35fc9cd0d961f4a35bc8e30ea1126653e81df093118a622a83d6892b29ec38384948c43114431043598b9a18a2099c13306b11abe1d1853488b714d43c7857280b7062402d8a808103020422d46a58d96072a221c8e711d22a04389844281c3038454041a5919e1bc2021ca7b008622c421381a48d2f0e54238840a8d132a1c0c487248ceb050409f84bc85072564141462594f617343d64615884a10f431242c7825200e430a40db858e144406d46718ffe2a0a0ebca87068e15ca0eaca7d03aa2ab40eb46618ed61adc0f4465f88b2248a32dc85507e5193e22881ce8c8b0e54502434d869a00921c1c9cd0705190e23285fe8c77032c22c85508a930d042a440e38f5609e41a980e28b3f2a1417d859e8c6b2a0c231831911bd18c654383410ef11896064888a8c37050c30d438387062a12310ca3711962d34501461b8a66280a30ac7090e15182e04788f28a7f1a7c15740af822602ba0e5ca7b0e2618a20dcc1b90a7e072c30044c38b021df2243c613045110ae331842a84df09bc243449b8dde018222bc45702e9121e26184868653126c1944409876e1022246c55f091906d635781b514f5140630886010c7e29f4167805d05f205f40b98a7a863f173440f8676860f0c7c66c80b9060e32cc6588ae119b512de213850089131cb453f41238d3a048a1f5c3eb150911e624484b687a711e45404057937e015a125c3d3049506860d08a7a8217042c54146098c9e2a021c7c38f150110c62188a8484f328dc13c41bb837629f21b8c371150d0a0640f828087e7256c1f9412f825e2a0a13bc277150d00ee01d8a7c837f192c0df407f80fe2a022e9c99f1501173e32f8a808b97227c541434b86962a1a2dec9d90c4116ce5058b6114090bbe41582ee84bb020c12e45a9803a00640f4401f8046007c0f445a595021dfc40d860a8b4329fc2d584488b2f165c543459991d2174a2cbc3411505012e52b806100951616238842880df090c028806e80930dbc02486228aeb025c47745718dd60a2c43e88148a6b2a1c2b98add0c6906960d28a7a8a3f2a144ac8a1d0df113ae4e58a1509d514164ac88ca88131bfc20444ef8dd618ca275c82b0c49139615a881f052d09ae0658952849b2a142af8a8505f6093211dc07d040208ea050c43f087202820b4c26b03b605a226fc13f0abe23d4121423984da08e225bc57510b1127e0b88a7a893b1dfc50e8a0a89370d04541449795060d0424b449980aa11b224bc5151105125653d86bf0fa5124e22e805d0fad1236041823c8473020c11c4479858a084c25a4475903619bc33885c90c321baa235c08308b7104c1ee444f94f6207c38085a4889325d453f44439502295c3bf882f0ef510ee3bf8a1d140d10d654384ef08fa1b92219c46301fd10c63658a1d0c610ca65418455065110be20e818b07ff020c41243af802e00441d7857707fd0db654184670b322ab41b6441b884e136a0d5c1ab0cea19bc043894707b1038e0718284882305ec3888a808813331453e8a7b1962181443d43f390ce20021edca830a1a0c4c311424b84960d6a1e6c087010a12e21daca7f012e1cca1d9c26b13b90eae540877f08d60b3c13043a7836e1d7a028c2b5103e01f41cc805086e72a041b9841086fb0df413443838d9622621c0c8dd0ff501de0a5807686e71c4426f4137950a13c409b8a84861705c41858a7c86e314544974367943a23743f9436195021c84208435794fa05c428a81ba849b2a1409f859e81bf29f428a805d01bd08be2bb87c4813f08bc12689a080db027c036840484bb20d41ed415782ae09721a9c01f003202342388404867b187c49986708673032c215424b876e13cc66788b304950bd653d8701064d0b662e689cd0e550ade220897c850f1174064878c80f70adc542895914ae01ec1d682d908b225c203dca7f150e0bd416c8b53050e0ce4503807b14fa1eac42d407b80f6198a19cca5705b2110421842f594ae) (ReplayFast.packedGroup 6 0x57c0b181670e0513063d584c10b7110a61888428871f10641c741ef998a29f40f781810c11132e53f8d1504b623aa259c10d0e15121e34f85610d4e0aba205c9150f9617d20c9cd1d04b624f204eccff1001022e53f808b013900b60c98a81031e295c016817f00fe29ea1b1c4590bad03f6180836281eb2394355402f94f62734316875f01ea0a2a016c1931502195c1548193150213d444a88e7031a29f452b840b14fe063c259802f005a13a416780fd14ae119c49b892a81fb025c07e440b82fe29ec0c9881f1501073e24181ce82ef156453f4013950e004c00781770d3507ee2388391081507d666c8cdb03ea07ec0f443ab9036121a0f6ca7f0aee025c0f68203045a295c1d5888488ef2a1c28a853488e72a0c1a08670886f2a1c1a082768823206c37243ff8192032c2c4409d813a041a038ca7f083a01c41ba43d38d46186433542f594f6206417a4219843209521b4c1b50fba220428142cd8afe0b321aaca7f0f0e11220c7c17d031e29ec2088a7c85c338ac2f342738d8a2a0a137ca83068218d2132c13d0ab506fe32586e914fa20ec0df830b14f509861db878f1965087618c858108c6252a10ac26d07fd084e043826483df33143c641978bea04f66ee8de4808f025c02340e380b20d5204ac095072e07ba004c00911fa29ea038c08f0ada09cc130400385161d7c2e381970d52000a004c5f70426180c1e98393001217dc3f3855f03fa07e41c8807108aa0d042408603101620342a8843708e619344a3843f08721734424866d0d3a021c30586370a22141c134823d047e04f444d847101c5084e03883930bee1f9c1b440e3850a15b4137400983f2085c1c8839308aa0d0441380e3090611dc240880b0ee6154421b89470b9a085430187e705520f4c32685c51092184c10985cd05c212142c18061007209ec3dc85ad0db200244e389b31152087410642138d1229f2071c1f9104e085c1c8839300e211541a086290b9a136c0c881930fce202c10982b1012a13ec2a88087099619b42fe87bd1252248422880e280131b642c689a5001226e434c43d388aa025c02c873c842b0e4422a8095042a13ec04384cb0cda1ef4494892101c7038c49a407181920f4c22a819100e2025c39e805907261b8410985f287a701c422a80970e7a016438e84f114f613b42738b1906820e4c0fc855107a6084c23986570ae6213442485110f8101c622a83410aa20d040388939072226f2038c4f114f6109c22a834103fa18742e683930722157c2fb87e7086e11cc21c84cb010e1a2453e84bd0f6213b42738427163219d42b9807104791876152861d0322064c3708095042a17ca406c1930f751ef623182c5018a011a10bc2170b15041606381048c131f943de840c8b7705043658a850a9a16ea1acca7b139a0d622c7c14502921e543044281903e29ec2788280876f0edc459858f12060fc225aca8101920b2c25a42ad8fba0ab2320ca8510da1902403c45d09272a0c53e84930ce11f5606f87d49003142449e835b0fe7096c3f9458594fa017416580d2803b115400e830d0b091ffe2b684028b8b11042e247f188aa0cb449145c5928e1ed22bec2d10fe10e1e53e82cb0af90df653d89cd0b8902f605e8387098902f61be80bc8ff714840b046a5803e2622312c8270c4911961f887dc85ab119416a45c58b8a1a921a8c05d06a11fce68987dc8fdf29fc68a825b1a3a2642076c0ed1166163c48189268f1b1fcc667858f0f1e32cc493438594f632c430283848d171a2c3c643058016148434881610609038e51b80e28beb38042fa47c59c0222422adce010ab51ea64168dea8d631fbc358435f9a6a0d7a1adcd3506b50c1e1838d0c817302e4685452181723432005c0b9001506d60da8520881b06d468443b7876e1032279c3b709e503b6076840c80f3183403c439f81920e7a34dc69b150d194e3298a8082eb11940ba44e189c22a1a0fcc34103f10bc61788a86857b0af453e47498f5229f231ec1770c79190e3e28a868aaf0e443a442cd859a190a137c55704dd0e0e514881c858f0e0c542412b82560b1a1dac7ab0769070e06181c2869b031c1a6461b8906186a3fcc7010ebe1bf21f9c89511b60fca329c65310111a9653d88190d491e36348878c860b22e4182478d8f1a0c123f9c0ed09e51c6653f8d1504b61c6224fc00d093d076e4ac81da8f23023403680fe873f032c01a41c3873e070a048c45d01211dbe38087110eae29ea2b7c76f1505024602e809085af1e44543417585ae15bc0ba4791824e2a0a021c79100851d262208748882f008c20b47df80ba22221d5ca7f012e0eac53f82c5100a0982270c4f102e21382381ca85143a256428f828b16aa1c0a3edc5cd036d182e13684130c1514964bc85248fab2a0c24b805d11120c443064079866a01e238fc0cb0cae12d228cca570e3e2a1a0aaca7d00ba14640aa46019502081440d86008e532a1c01887288fa32a0401987cf801a29f23e6ca3708751646433827a85671574159843f0b211f160b889128f5b186425c47a980ba146a31ec4910c791a6e30187568ce7195c406427f81462da413f41cb8d3619ca096ca7b025a04a44e685c503951a5e06081c28bff1174064839d086d09c61388a7e8afb29f402e886288d30b1428684690afa17fa2edcddd15061ac435a87a90fdd))))) (q (q (q (ReplayFast.packedGroup 6 0xb8444341df9032273437e41b98ad215020d9c341056d06c61968204834328dc48b4197950e127c39240a38906028a0c3c959030d064e4368994830f13443e64183866e019a0bcc45502d5010e5418043024e2a1a0b5c3410aa1010e0bc8a8307221dfc021881b150e1bcc1a08515064a05ac0de81df0f4e07e42a341798efe010c40d8a7f15061f7c1e3873f0faa2a1a035c18f02e201aa0b9c9370ee105b60b284ae82d7049c379872481af345406b8a7e82631dfc52b836680ef01dc142404380861dfa048c60d012209d203ac1c300e9005e1a08476802b005c00a8333130904b645787c48243206c5268a190a15046e01c8892821b2a0c1a0880681bb145c06e40ff887a0cb44b540e192ee102a044cdd1011103760d9866c81af1f940c940d194ae016a05bc2c904e502d6046811301fd010e3478042815306f40ef40898f52065a042c4d10c4101ce3f181308087010c02f82cf08b22a1c3a5807307222a0c4bf8341057a11dc18880a905d101ce02f82cf08b21324543808500e6206c3fa806b150a1c94541408588b22b7c19f89be80e71d2c22c8a87059e017c0398a7b010a02d402f807314f62a1c167845909920224063860309c2145454140b5950a28741c88959010209e42d987ab0f2219e406b8a82811329ec0b884590e960b3c02f87d708e50216543808506822a0a042c74b00e6022402f82cf08b213245438085018e16743948a828113017c167874b150e01cc53d817108b21f5c239408594f62a1c0b882cf08b2032c3eb847280e72a1c0398341150501ce22c82cf1036017c0398089150e017c04280310e4a2a0a044ca850d9628744e6850b01120b3c065879b14fd02261418959010217ec2188257043e12b453f879b06c60eac1cf4085859e1164065879b14fd01ce021805f059e11642648a8707520b7419c80c70b3a1ca4541406787221eda026c60d0cbd010e543804d008629ec32b8a5700ce1a1c53f8599112a1b8c54180e100122a12033ca870cae295c018804d068a010c53d874b059e206c02f89370b9a2254541846300ce02243eb80c900690136039804314f6206c0428a570cae2a1c0218a7b009a1a3436e8a7f08860024541404d80e6295c32b8a870062010c53d874b059e017c22c804d01921f5c2394085950a01ac3fb8084809b206c16786570b9a24dc52b8459011200c4404804d08a2193c53f849b0722165c3c88670810b287452b8657088626aa039c073150e02140218657016a00c452b40b5926e19ec53d8657063e184c30c881b0b9a03443468a87072a02d449b8a7f14f6195c40d8a570dba165c22189fd13ce13343fb821703421be205aca7b0b9a2a1c40d85bb016a2a144e6812d0dc618bc37b8867030e13ba039c07314ad02d621a834f07b101ae0358a7a80e702140218a7b0cae0b3c40d805f016a2a1436589370b9a0d6406887f7016e1d4c2e6830310ce00d4309866d00e61f0a06ac337087a199a05bca7f150e0e5419b843d0432123c0f640b5950e195c018872515050226309895d106619b2042c9330c3e010c53d8657010a19ec18f40858cae010c53d82cf00be1d3c2e680dd016e0b92035c6cb06b1010e32b874b059e206c02f8043126602241a28897112a2a1c541817104fe02145428a2b10e601ac33d868708220c8c44e83ea8113022452b406b9506118c03586708113010c32b80890d1a1fb2044c04304fe2a1c32b804312661d2c30f80b508b205b4167881b00be1324044816d08fa13c42cb84da81132a1443980d5150a28ac0b6865710360b9c15c86c30cc60e2c0dc841b037a123c04440d59256035423940b5903605e42e180b50ba503764998657103612cc339406b811a20cc03580fe81ab0b3c04688330be201ae089833c80870e4432b874b059e010c4a3806b15b2107c210844108462a1c54184930a2a1c940de81de810b2a1c23e837080d701ac543407381aa0372035c05f059e1d2c06b8a828087295c02f874b010a05ac0c1807300d604343428563126e195c4d5806111ce23a44b48a0b04ae010c2af806a80872a141c186c307be197418184ad08ea0fac450889d046208dc021410d859e2a1c06b8a8280d701cc042816b0cae206c03581210d0a19e41f0840f02362a1450e810d0f5628dc3234121950e1d2c167805f01ae2a0a040c959093901ce2a9881b0cae020403981b10d0a02142e8806b07ba0f8433c82f3150e01f4112863d00ad0206543874b059e017c06b8a8280d7104c03583dc80e72a1c2a9881b0cae1d2c167805f02da11b434283dd07c201ac33c8a8306820482035c087059e017c040806b00e608a433d845901fd05b60b9816c830702141138685045a0c0450e818312b20cc418182fd0cf20aec37588a50c4d0cc634283de86030c041ef422d844e1a14542830107bd089e1138a8682db05b42e942278e960b3c02f80d71505043624e8a0911d2196205ac9370cae0b3c02f83310cee19ec08680b505c9035e0b8851a810b2a1c042881b01a2035c342851d07ba2a14113822d12b20ed424e40d789da05cc3a582cf00be146c5414085810a2a1a068c9370cae0b3c02f8087066219dc06880d70cf60b92042c81b0a9a1a142a9808507b9153627681730e960b3c02f851b150502160438085066113b62768a7e87b30c042a683d889db174c064844a89cf) (ReplayFast.packedGroup 6 0xcc53d8a8105fe049c1a081a30722150c52b8a850902076c12684f11076157c27484bf0e221c343ca82f10c6e01840fb851112d61a0c21c822904d2084a17fca7d027200cc53d8a83150e09341a08a851502049c0d1848104871174306855083470934542813f14fa2a0441d855f0ede13a415a8757073208ec53f4177856a13c409f81430486236453f8051098904e65408a7d150e2a0c09381770e02207c2748a7f059e2a140e1813908fe1204301860d01c504e653e8a83150e05dc54081270e02207c2748a7f03460b3c09c80c701c504e62e681c308ba0d0440f8701024e2a142af8393100a0e441eb86e10b56153c3ed866f0272021c119823d098a001417f875f0646128a12ac28508e202ba119c053022a10ca0d1ca8114fe070c22e8341150a09341cc80130d36183402c85510c720f340d184de82ef2a1c53d824d150a13c409f8a831502157c1a0845d06d2120c240860d0aa2295c53f81c30732180c31b82a900b21eec0bb8255146e14f40e786ff0c361e5427a838110de21fc18184c70465095640284810682095421c83910c1a076c27881c30732180c178863701c6144415f82e30ffe2a4a1b4ca83150e29ec1268a850eae0e640e18a7e8227070c3ce41038226040a164c65108a1070667f8c2b0f3e07040b382c9116e24221b3cdd1016d079e32881e6816f37746f280b686430c8445341e583ca244208fce2b1c3e08c408f435199fe1aac457802102ce0d421b1c949129a195c226877b106213a21afc2a706e907960b181d0838333fc3cf8021003209cc0e081e48637331418d8a7c86b3245420580210032070449e4357818a038a16accc505aa29f207ec04101f902de67f8c2b115e042c0b3840903a2220405b41e5910207921a8c15309950d3e62a8c5311021a8c488430d88020c3426e433d931609941bd87c8855b33fc010801902ce07040a982ac86371e7c010801902ce054c0e0831b18aa314c44086a312210cd601081670bb90cce010816702a50cc64c887f306bd0cb671082e085ab29ec658860508c90a960198cb284cf195c52b85b0829f38ac11882a505b5047e71782d480db2a040648291058a07f42c0845910c20cb404b833500da047c2628267029e17ba196c2c5019215d2136c26d09190c8e21385ae81ab0e4406a416594fe096c68a8cff1856132c1b28799036a0da40b281d0863f3a0416d431d83a20602163c1910fce202c04a42b7856e0b1a180c2b5097901be278813f0abe0ad403742fd95020a8c18e42af855e010c49f866e85e71594170426189e60982173c30702c10b966e8822d04620b6a16ac3e907aa0b5216ec2dd076d0b1e13f82c685c31af433282da85bb1f1c3b242d38db60b4a09bc3bb077a04dc21242c785be3a8416342db8cfa228c16ac6d5015a0b4e13f8ea1079e0b1e1fb82788573390416d42b787ce1b5a159c3e71d290a9671986cc8017002c348427f9da6178a13cced30a7509c640c87f880c715fc03140bf817e2a02113c011044d005e00b8a86839f11f40e7426b82520df205ec37f0179008e4b18a80803b008c00e42578f062a0211bc58f150108962bf82d4812b080404a421786ee2a1a0edc4f7056503860708a8282570edc20640fd89fe03f205fca53108218fa049c1330509010e29f86a1090d00de54380370086077c541404380862a1c01b8189017e29fa021c217150a1dfc52b803703b6010c0498483143a04ac11280d5150d085e543803714fe002454141df819205e20edc03714fe29ec064844a817f0a9405f87148257195c09589cd0b9a1eb442886f90e0e06640ef41b3884e13c43e94093806e1e24541406781260d42031c2d308ad00de1c88037150e06cc5414037806e09bc543403780c62a1c01b833700cd02a629c8632806f095c01b864b01522a0a01bc257150a256454380370b9a273421881210722076c52984ad15060d0419285170395076e12b8a85143a256401b8391058e219c53f82d108b22a1c40d806b0efe076c1c7835308e500de543881b04ae2a140358a7f1b92018c7258c2b1a7e29ec65981e304d609c470c8a8309e60edc18287fb11721ac42a58eab187e2a1450e8a7f0a2a08dc1a081bd042e3b4c36481d1006e0cac06b808884d729ec53f809708b22a1c40d8257150a01ac50e877f03b60e441a9811f0cf209ac5414271812e116450e89590efe206c496807b08321f8c48f85f90722281c3d5840484d70b4440d8a870fbe09ac3a441d5872211541ab81d50fb1095e541806307222a1c28a834107260ba40c284d881532a1c40d8a8500d614541a083250151018e54189430cae206c12b8a570efe151c221860f105e29fc543877f01a2295c32b84b9126e2144309803908a20e44495849b0cfe145402e846305a2034c28d857d00c61f62095c657097224dc09586130b220e2212bca870a2a206c53d817114ae1dfc2a382cf093229fc0ea825714f62a1c0b8872484af2a1439d86ec846f0f144e9416d8c96058c0b642319c56192409e8e32845b38ac2b286ba827b04f43e24227812e11642f2408f811e104c2014225874219120afcd2b04e234a2010c023004209ca0aec15d02be24120b3c16502ce241200cc019003609ca10fc9590f99086646789aa806f3a047158565006d085e2b981bd09b2120c11041f99b921aac2f087c483db)) (q (ReplayFast.packedGroup 6 0xd3c067408b88c61d5404588290801036e540875900262a1c23f81c6819f13cc1db8521025608d445c8089122a0ccc125409b808a2a04543817b09e2004c1a5880b05f902565418a8102722a1a027c04f08c101ae45786a5012901165428045022a2a0454380c905f9011653e8767150d005e54380170b1629fa018c1150682004c22e824312f20bec18a80cc802f2a0c022803114ae29344f589f514a62a1400b839d14fe2a1c1a0851701360d740678a85073a0d0452b881b00d6145413b8573091e0ba2067ca7d022a030422e842d0186031c4bc843f0b3a1dac0ba86af0a6a2694288850715260afc2bb809702ad03363b58814813718c42c3818f01e901160228a87013629fa022ca8714fe005c0228a8501ea063c38d404594fe2a045438045019e03343894045808a2a1a018c031150502fe715856505d502a6065864d0fbd00f6615826103de1f9462a8c5311021a8c2814031950e005c53f8031007a2a1c53f80a9150e049c00b881b08ba00c453f8341073a04543bf895302ba036c06485ff02f60a8421f813105e20b8c2fc40a98b162a1201ec0eb022a162c542403194fe2a1c1a0839d002e29f428a8031150e29f428a8a7f06820e7400b8169086e00f40c4823b0e8206f4241848f0ace202c110816d02e61d8c381403d94fa05a428a83411502169440d816d0efe09a40c7845b0dbe02fc54281bd0906149c09084e70442147c2d685c901521d8a018c45d0ece01744bc881b024e00dc3bf8301006218fc0aa8a37007a06bc07c899d134209a40de8259150a04843b540a9835624fc18180a882eb15140dc41698196192c3c0415d89fa0ce44aa41158c4a29ea086c61309a903d635f8a7a812b30ac45780f5069e0f9203ec5650d79019609d8168802f2a0c032852b150e29fc2478491012a08fc00b864b064a11541a0855304a2183404b817f069a016431c84170b261744262883680cb204c53f4017802e2a1c032881314fd01961ce8491091e22ec331807d1085005e00b8a87022a29fa00bc027012a08fc00b8a87150601941ce87930f2a280453f822f04a20c3c4bd4065950629f40138095047e005c5438a7f11fa0ebc0e1801d04a2057425f4017950e005c154825114fd005e52b8a8305ae2a1c1a083f308b20e7427a801709ea11644028a7f11fa15dc40981c3097e105c247815d0b39005e53e801702e21efc2b7811d086e08ac247863702ea0fec306896b10e204342f9843900ca0b3c16080570b4e166c0cf827d11b109460e1871282bb0e6415a834d0b250236231815d12221bac04684131042101a122c75b0d8e1c0416c423f812a0a6454341eb8746145425441e794f6207c49b89cd0b9a09441c441679502084c541415f94f627342e683a710da0c82082ca7b103e086c08287cf150500866ee86b50bb600840b3866102bd041653d89cd0b9a079c12284bc818b123c24880c4812b2a0c5438341020a0b0c53f839d14f6204c22a848f0922149434e81eb14f600cc04a82c883d7036453e4105820a2a0a08ac1c3012e116438980c70c0d04161618a8714fe0b5c013839d14f6207c4e685cd068211744bc866d0cde021c22e81c30aa615dc04b8713082e031c303810514fa045411f419994fa29ec4e6822b08e605f43f081eb0af20664382430194fa03241628189021908fe262823e85870b0c54342c98a92204c06680cf0b3902561a0864d126e154c0138a7b139a1734409848f09220b1c40584cf0976025425e80870e261b1c11f87bb12ce14da161c39d05922a040138a7b139a173406488d314fa2a0c0b982130c9a29fc23c871b058a040c0be84e5075e256451b82c285932a1c5408a83059229fa17fca57077e1df211fc90b047e050418040c58fce2a0406284d285930b1440981cd091e12441ab8712858707641d3407982de01e2031c51300c50a7e54080c50f6507961c88459039a10aa0dac29f06bd042e6ee8dc901da37446f28c3f19fe30ac08581e5110206d20f2ccff18560edc6838d1d1b922a0c12688af036a059c0f242ad8682154214dcc2b09e60edc16e82c319650a0651b83b10dfe1e54140429595060d0422a8a7f0a2a25fc42983fb07f202f4399418d818a0a6a03accff100209346e8811e804f2a1c5418a850726009c392818d00ea29fa140c94f11ba07da134ca870dd21c92126cddd06b61e8408541cf950e14540c481ce81db33fc61f80ec82bf33fc284833081db03b46838d1d127a057a11dca870a2a11f43a3416b80b617b2060ca5708ba05aa033c2cb0182019a11cc0b9001503f61bc80fc82c733fc61582611a0e34745418cc514fa262c19e816712220ab40b1831c835b0b141c983570359084e1a0811a839f0d1c26c41ad839a1b820d1c701031e0a520bbc6550591009e0138a7e82730d0408dc0c908ba1542013c027150e2a140048a82820707f40e181018fce095a077c10302020a12028c5cd1502207c52b8937046e183c3ed811a804f009c5438a7f150a11f4409402794fe2a0c5438a81024e04e453e803314f6068c2418a8505fe295c01388dd0dfe073c4a7879503ed009e54082ff14ae2a145438a83024e04e453e803314f60d040d18481049a13c409f883b0abe0e4400e8213056a05dc11d84df04720c2c13a8051050a0a040d6802701de26f41e584a084272a0c53e8139150e) (q (ReplayFast.packedGroup 6 0x1fec18288b90d62152c75580a51d1e033466283f101ae022403e80431c3230ac279834108ba022c69f80af070a0c146e487fb11721ac42a58a7b0c0a32c400b800300422a1401385cd014a033466283f101ae02246e884851d1e3aac0198c3f0e020bd468a8a7f0efe206c7418e4b010a294c52680c1024e0ffc41882af05e6387c0358ddd1bc9010e71585650f1604045298a4d024e0c9416d8043039504061a0845d01161802066ca7b090a1c041a0877f103600dc28a80850182030c06383ff0c061cdc08485ae810b194c11b8084814b005c0018021004e0d0422e808b015e29ec3808a7f0efe206c542847b043a033406082430a460ffc05282cf06d503363298237090a0212057c02114fe037c1a08a850726090a050ceab1c961c9418f408b8192154202aca1513921a52010ca8314fe070c0108a7b03b6372461584f319660edc290800b0ff60f0c00181df1a7e22e43588055011600dc53e821d0832005c4ac84a71d1e00741c88565012e11541a08cc507e228743bf881b1c56392c19280cd02f2057431d842d018e294c52681031d561dac740865d0f62153c11485c30142035c6e887a904ca1aec16d878b011238643f183b90f5610ea050c5a903d207d42628083015d01565418017004229ec0458101094e3a3c6158cb30142015466283f1020f3aac6e48a7f04b6345461583b719fe341c68e88fd1a7e24f46e884f30ff61fbc3d4852100160f0c35882651c96070c00e8179018e040c74082e50d56039e265816503d2039c30540558682116453f81710a2a0b441c8805d0e46047419f82e902a201541aa40a1814229fa080c21d14fd03c674282b3094e0ada075c26d050901960a58064819b1444112408b950603ac0018017064a022c4ac8a37024e03c410f808111ee294c52680cc81e3008453d8017000603ac045806d02f2030c06381031d0238646e48c2b09e632cc1db852100161fec1e182131a7e22e4358854b06820e44216843f0aca3aac2538e8f1a2a29fc7258cff04b6341c68e893d01120b8470f810b1b9229fc12d8d1518560edc67f8d071a3a24f46e880f11bba04046f28cc507e20d42081c0130dc1040653f80630529022e22c802114f614341a0808a81d7008453f8a7b150602861c88a7d00c60b440b8809708b20d0406f8749085a090c34280a1062215b4468409f950632cc53d83f106563314440891d0a2a017408e82d100ed00c63018030810f10640c3406d946e256450d88c90aa90086541806d0006077c01983910682008438089cd103e1734192812701ba19bc3ed84e9010e0b3c41e8a7f012e08cc0178959013e287436581210ed6064c138409f94fe007404b8391085a11642628449104a09540a383c10852090a010c0211505012653f80970682116418c850d0b02012448381fa804329fc04b8d15064a005c001806d013e30fc3808605103e09144e685cd1c96372461584f303be15940938d3f09d219bc3ed82cf120a08cc6ee802f01c63aac74784a712b228dc0ec80eb049e07441458271198a098416c81ef03020c5c3548cff05ce0c143f7802101ae132c4c3860b12e637441b381f90f3e3a040b1832c805f0b3c3f0802f0e6a1cc400284d70a5216d410640eb86821d3428a874501f22672071c45d06821434045409f88ba00cc06482ac811b21e4359406d80da2a0a045c5510a6a030c06388be80db29f402e85150682116453f80df067e090a023c04711c2087a023c49504d6061a001ca87150629fc54080c9020e04040758003004e011c53d808b01ea24dc4e685cd058a040c04b857501c601b427281a3000a21b412484c50fc2229c49288cd12b21d843ae809f116a02342974107950629fc54080c90116011c53d8101077e19340758003004e03d449b89cd0b9a0b1412b8103012e13941638249097a19b4369892512b21b042bd849a8203234c53e400f8572003a075ca8714fe03ac51b8003004e2564023808b14f603d408081d902072a04162893714f627342e68257019205f42728297074e217432a86510ad504064698a7c81eb273443385de81d72a0c0018027008e29ec4e683410c6a29f453f8a8308ba2a0406483410a1a29ec162846902060a5c0d1831307360674153885d06de222c1e583c9028202f411e40db96ce282204dc39b0339025653d89cd0b9a1f6c2bc886d005d02364a284ea8117059c5434067811a0aec139404795020a8c543817b052501160f6802d91460fd4007c8f105a5000e5418a7f012a24dc0228003001e29ec41385cd150e19b40438a810192095c148802d084a1ab4370400f95020114543875908fe004c40582fc8007011c53f8095001e2374540864d00ce000c543406794fe036c0224047808a2a043448a7c801f2a0c53f8095126e0114540809b14f6209c2e680eb008e2d8c5438067000619b40d681cd0f62003c0c888c6808f005c022809514fe026c53d80eb150224dc41385cd02022a1c24280f5012e118c16280cb0caa05dc0238061126a1eac04540f58cda021c1c980f48203025c1438a7c800724dc53d88270b9a04342428039012e118c16280cb0caa05dc38f879b020e09ec3f4805f07a600043dc83270fce000c0438397108d019e5438a7d01be019c0e740f5950213ec08040eb926e29ec54087b5010e2a1c1c984fb0201033e6e48c2b122a) (ReplayFast.packedGroup 6 0xae541849707220c44174402180060014541802f185613cc67f82391b92077c69f83e30aca38640228ddd004e00642538e8f1c9638ac05c8a7f1a2a1c6412d88b90d6225cc2a586bb005633141308d071a3a24f41ac8dd10f163794755802d05da093405b82d5187e008415283f080572a0c0ef8d3f185613cc67f80b90e3222e40018a7f03fe345470c8045092e0c442d58227006600ac53d4045950e001453e8a830722145422a800314fe080424b805d05a20c444df847305f2094c1a9404384620112017c34108b20e44107852d0a6622ec21680f70ba900ae0b880050aca38ac61584f319fe08e46e481df1a7e0f8c358854b0d76096c0018203004e00642538e8f0536341c68e893d01121e2c0504029857a094c0ea4019800a2a0c10e8a7e800b000c0138143003200143a8820314fd008667f88af066a093200cc0030032080c53f401b88ba2a1c1a08477005602cc12140199506372400c8d3f185613cc67f80b90e3222e40018027000a29fc0ff801b04022a1c33180291bba25cc51b895903b23a3c11c83e30d6201b470c854b094e008422e8eab04b634547258243040a0e6c4bc802b198a09846838d1d127a0d646e88de5005e173440f89cd048a1c040db866f120a0a2c3af88af062e0b6470f89871d020bca017ccb307e20d4470f82f31d02157c09f84f105f611fc271898f095500ae543847701f615ba014c02101c62a1a010c45d000629fc0ff8201150e198c00d8005004e29ec40f870112b228dc1218205073625e40af80950a1a0c4c3c2401b950629f40018a7f03fe08041a18a870a2a017422e833f048500660018207150e001414781e4802f036c501400580062a040fe8a7e80072a1c00180210cae295c00280270efe00ac4aa8a8514fe0024541400782ca1e7a002c0050056000c01080070cae295c3bf895502f603241508a7f058a185c1558a8314ae1dfc39d83410b2a04c41c882f105c62402003ca831b9230ac2798cff047202e438c83c3000a29fc47e8d3f11721ac468a8007187e00ac00b80030042295c6ee80491d1e129c4ac8eab00a2000c015802100923aac2538e8f1b9230ac2798cff01721c640028a7f11fa34fc45c8ddd12e60d0400b8a5708c608e41e186b11a2a001c61f801b0aca0e4400c88e704c603d41878cb3013e200c2b7810b01da059435c831b067a3864025401994fe005c00180210056001447e865714ae118c1a080490036025c1c88565003a1e547558959094e3a3c6e48c2b09e633fc05c87191a7e22e46ee897304720f0c3588d15000e30fc02a893709ea1c8415485c3016200a415a881f0b4632cc04f810b01da05946e8833d03f208b400c87ab0bb2019c70c802e803329fc15a85a3012e159400e8e2b038623f469f86ed0da616a400c891d04ea01bc3cf885b1d023884662804280a31d440d284bf1c56007470c82b5103e15941c8854b0b4632cc04f86bb021603b40b2800f0f3e0c6c00c806705a21302025c22d001d00be3cf800e8053017c1c6866f059e20f43a184ad046603cc3d584dc80371e543c9803912b2015432b8a57126e237432d8a370a0a24ac2e1870f016228441b1805f1386275c4d488ab134e23043ba40078006008400b802b000a29fc47e8ddd1b92096c69f8d1519fe30ac0198cb3076e341c68e893d1ba2379454184f3047202e438c83c311721ac44b9833d0682295c231854300aa076c0038a7f0386076c47e8a830682195c52b84631076150c3bb821d08be143409a894f0dba225427a8361037e169c25f85810d6e18ac334869300be00a431183db017a183413a88d904be18e4258819f06e5001e74784a712b23aac140822d012e00742b28391000e0e442b2801d012e256425388fd1076195c52b81490f2a012c2d384bf034a0d4c36985a300de38641398e81115e047a003c7a3029a225447382630f7207dc187815312a2006c401846f198a1eac2bf86b907e2283470c83510996284400780070f3d003e7108e2b01121e2c007401b88ce2a0c53f806306da25fc05e81c9038a1b9a002c0030056008432b893714f6113c2e6881f139a091438080f50fb6212453f8051074e0bfc54180c9000a21b423181e7058a1e540778267003600ba015c02b1505012e0a28129009500ae53e80030042195c00b8a57068200ac3bf80370df61ca2015c027068229f428a80030042005c52b8a7f011605c40dd846300ba0b4401580a511ba141404c8670814b07840ee8a7f0722018c244856d03b6007454986790222182a04cc5630429003e4c185e90bd60fd4007408b94fe009c1a08a7d0a2a000c0108657002e24dc53d881f10921f6c231805d05a2037c0458a7d05a229ec40f85cd12b2295c49b8281094a0662045c01d0e46048c19f80d8810b0174194404381321aec3c58e2f07aa25b415c80f080432a0c0018021004e2a1400b804300e6004c03e4043800600845428043010a030400980c3018e1b82042c0030042009c057834108ba022c3bf812712a901f61a08393048501ee542813f09e224b43bf81a1090611440e982b102fe0e6409b859f07a210b2039ca7b0e9e032c0608a7b103601ec496848500e501ee53e8037001a232451b807b1189010e057834108ba022c69f8e19002e000c01080270efe3a0c5428e4b1b9230ac2798a7b19620e142e686050e02)))) (q (q (ReplayFast.packedGroup 6 0xfe01f82de809f2a1c0018a811286206c4a983370196197a025c01f02a61bb43d5804e807f00fc13c4049808e04bc26e40479506014c298404583120a72021ca8314fe0e540018a871026123c24880fe807f02b4017403180620c1a01ec94d0b7900d63a2890e806313cc16e8260805f3a84223402d9d5609fa015c98b0d7500a628681ea802b207c122401180220052012c18b085e04ec1204021874a1a5a00dc65711ba29ec380881f139a173449b8039074e143c046872e80330e640e1803e802f06c4001401385ee026a007c31908aa130a003c21d14fd001652b8183150d000e541800f000e001453d874f0196004c00189e90a922a1a001c0130006082c5404013800e0014007801300e62a1a009ca7f000607f4540400f801e000c1018a7e801f001c0098005001e000c0a18019150e005c00d8943032e29f200dc34100da01ea00cc0070026000c0a188ad1509004e0018013040629fa009c019150e006c009807c803729fc0038005001e00dc53e892d0006050c54284190fc60e4436787a5082a1eac41f401980320014007803714fa250a00cc00f00060a3c00c800f000e001400d896501461d6200dc005000e003c0018143150a28ac1058a57043100660bc8a86802f1d6424181a0801f000c54081fd14fd001e5438003000e080c53f400b9c5615943c54007802e00140078a81103634fc0058e4b000e3a0c54283411c32000c0a18dc9185613cc093895314a629347558a7f1a2a00640038a850016004c03e401994f632c41c282f50b9a1ce401986050ff60c144188c3f11721ac42a580191d1e0abc0668cc507e2035c6e8808905e6387c0358ddd1bc9006623d85230156090a00bca7d000e2a1400580030e4a02ac03e400f80160d0408d400b800e2a1400280030286002c00b8a570032001400181430df6295c46e8341051a003c3b789ab0eb2136c53d81b30f5e12e200cc9430ba629f40c78724802f2a0400181fd14fd003e3448a7c8017001c5428005001600dc53e8943001229fa005c003150207f453f40078006050c003800f0ea2295c0028003006e115453e8943051e0a2420c828314fe01843878543001602c2007c003150207f453f400b80be1e6a003cc2b09e6001c1308521001637240018a7d001e005c00c8d3f07c625642538e8f000a206c02a8115198a392c50e83411c32050c09389551d56294c00d8e2b0aca0e4422a817907ae01a43b580c702063a0432e86cb0f6232cc06e819507e2174401080050006050c0b685cf0dde1c440d34021987e00f411a88b90d62152c35d82db0f16033c6ee89728037000c00c8143000a049c4aa8a5312b2206c02a8a1d0682087c51b8087075a0aa42e180dd08ba03043d8897900d21dac018865c80330a3c0bc4017800e29f400280e30229003e1a0811b1501001e002800311a6006c01b8a7b139a011a002ca830032009c0018143000a001c007820314fd003e4678a570de1001e0018a8103fa29fa002ca7f1bba37240158d3f04b633fc61580290032295c32b80210006050c308881f19660edc683802d004e080c68a8d1d127a37446f28a8703fe08041a38eab000a20142538e8f0aca38ac70c84f304720f8c05c816111721ac42a586bb14f6205c02a8391003a001c3d58a33145a1b4c04786d1073218342d581e9115e0164012800f050a1e7c26583f1198a145416880e900c9001e0158d3f04b633fc61580290032295c32b80210006050c308881f19660edc683802d004e25641018d151a3a24f475584a71d1e00142b28e2b1c3213cc11c8dc907c602e40b088b90d62152c35d8a7b102e377402a8a8708c2005c50888e711d224641b0896f187e042c368809f000e003a016c005043a29fa015c00303fa29fa014c003150207f453f4021950e29f401380210032233c00181430a2a00ac0b888d314ae00a4378402b94fa145402e846300420064013800314f6041410d802b15020cfc1a282070596062405d402b8fa207f453f402180422a1a014c20f042214cc0eb4021985613cc67f80b914fa331c16e8161005634fc45c8d07005a32cc1f88a7b03c602746e48dd10f52386401080190006050c06880050aca38ac11c83c30d62152c35d8027068200a468987dd04de3a3c2538eab19fe078c28484770c8614cc7408074805329f402e82d1005100b60108a7d0032000c0a180d10a2a00ac52b865700ba118c49b80270b9a207c07a87fd006a1c9c337850105621a040538347016a19c2015ca870042000c53e8209040e0d1c015828900ba0a3428d851508c618dc0cd833f00ad00ae53e85150042000c1468209040e0d1c2c2828900ba146c1c381fd039e18dc09283910cce021421f8159096e0ff40ad4021950e234c53e40199b92001472580191d1e009c2538045150e008468a800314fe07f4101825b1bba30ac2798cff01721c6469f88b912e62a0c755872d03fe00ac1308d071a3a24f411c83c30d620cf4116802d198a00bc0028c2b09e633fc05c8719000629fc0fe8d3f1172096c68a802700322a0c3968a870042080c0ff802b04c2341c68e893d1b9208e41e186b11bba25cc19e8dd11d56129c7478e4b0fa230fc05b813d029e01f4740402f99660fc4083402d9a7e33fc61582611a0e347449e8dd1198a37745418a7b19620b543e8860506ca093461f81c10085) (q (ReplayFast.packedGroup 6 0x28dc46e895914ae283450a8657001624dc1c68831112e24ac4a4853911f62052004c0210cae001c53e800b000a2a0c288850d0006003c006875112b2295c51b88dd02861e4c3ca8029141a076c2b18a1508ba008c004802709ea1c840128007001e00343a884f50cae24dc2e181b6804b0ad440b8025126e00e4058892b00be25240f88539061e2052013c00f07e6001a011c02114fa001c00787510f2a1e4c32b83f30b7e196a010ca8300060cdc54082a302f60a4c22982070c29007e28a8a82803b237428240199506118c2b7401591d21e54501400f800a009a006c3a914fe000c21e8a83150e0cdc44581c3018e1c4a002ca8314fe00345408005150e008440980c51501003600688ed0005003653f800510260014543800708fa2a1409840098ae2001a002c00f0efe001c51b8003150e0cbc0028081150a0e4c004800d14fa0054007877f00060014004800d14fa001c51b8081150a2a1c37d816a802b01340c284810bd9003640d8003001a184406587f08013003c0038a37000600140408a85150e002453f400f9502000c06a8a86801b088c540400b94aa00f2003ca8308c6000c543832f000e15bc1888515025e172c53f80970016131400680050a322a0414f8ae7111d00365418003150e118c1978007045629fc00a802712b2003c00580a905a218d42b7830f0a2a04bc02e85cb00322a04307800d003a2a0440f84bf0e02050c01184c10e9a00d200ec01d0286016c02a80d30dd9007653f82d10f2e1c8c2bf83ef050a0974305810f0aba01c200cca7f150e2a0c003851500060cbc2e58463025e131404b822b0ade0c4416681fd109a223c0da8044802b29fc5438a83000e1454001832f0b96118c09784c5012e15bc188822b009e00dc0c482cd03fa213444781b50319003e0018a83000e118c543832f0ade0c4453d8a7f0a2a172c097805d05a2016403b400b950623b400140079bba000c541837b00c634fc6158cc5006209840278cff0d161ad40b088b9004e129c0308043000a001c74785651c5629fc68a825b0eda24f44bb802b001e007c016800300c200140318a7d001e1c0400f8023059e195c019881f100a2a0c00582331091002e031804f14fe00bc005806114fa000c0028063001e1c0400f8023107a195c40f8ddd1a7e30ac662803104c2013c67f8161117234543b68a7f04b624f4013895901c238644998a1b05de11144e688730032189a005c00b00322a0c00e80bf0086000c030800514fa003c380801f00460b3c40f84bf028600cc61f86051a7e30ac1308cff1a2a1db412d893d004e2564662837b1bba014c26287ab0bb2386412385b7099600541e6818103a2015c412402f94fa0184031804f004e003c0218003000a1c0400f8023059e207c25f8143006630fc71585651bba2a0c1bd8d3f18563314018826119fe1a2c35a8161117234543b68a7f04b624f44bb802b12b2129c543800708c600740ed80191d0200bc0c08c5518a624743b481170232014c4d687ab0afe15b4072402d85aa0d942db812d001600b40308a7d00060014031800f0e02007c011883d059e207c25f81430cae29fc027802712b22a0c5438007100a118c1978933119e0bbc22286b9080201240ab830f0746268a016ce19048e02fc1fa86d5005a00fc2af83cd0fd5007e00188ed1505003e0318d3f185609840278cff1a2a1db453f825b127a009c0018061000a33145438a83065e0dec6ee8a7b196613e41f8800f0096019400580bf072210f40e181db003e16a402383790082132c288884b0b6e0e6412381a91c3207cc46786b9107d007e5418a7f00960194005801d000610f405f800f198a30ac65983f114f6018c69f8261009e33fc68a876d04b624f4021802712b2018453e8005000e20141bd8ddd003e131426585b7048e386446781a50d72050c028406580c2003c6628c2b19660fc453d8ddd00c634fc0188261009e33fc0b088b91a2a1db453f825b127a25dc021802712b22a0c53e8003000a001c402846306f603840968e190b6e233c26586b90b520ee400f404b801e33146158cb307e229ec71585651bba000c541837b00c634fc0188261009e33fc34586b502c222e468a876d14fe096c49e89770056010c0138959094e018453e8005000e00bc7408019827e2a0c543839300060cbc21e81c3003a006407e839903fe120409980ea805f25dc53f8e8f0aca38ac056802f04f20b7c01686d507ea1e2c00e80e1025a38642db8a1b099616a4025405180a21bb200fc01d0722007c02581e908e2020c47c400f998a30ac65983f114f638ac2b28ddd00062a0c1bd80631a7e00c4130804f19fe1a2c35a8161117234543b68a7f04b624f44bb802b004e129c0218a7d000e3a3c72587f1003a0194740867d0daa00b400788a30f1604b407385b680cb2a0c00187f1018e00740e1843d150e0cbc1c9855f0dc2180c07e85ab073208540494063950e0354001406180062a1c06a8a8080b329fc04b82d102de16ac2d0815100f1012653f80971506118c024400f9d022a14253800e80af158c320400f950e000c27c8a83065e010c1e78279005e02b47478217069205fc007403f9d0200fa02aca8100fe1c2424d405394fe025c231830c80a329fc369825f028e00660e18a870032000a007c1350916003a027ca81006e29f40018005009d) (ReplayFast.packedGroup 4 0x7400780070035008e00188ed1505007e01488ec803b2a0440f870109d1006654380d50005004e541801300462a02009c00311da000c007800714fe002421e80130ac6003c003801f004e29fc00e800314fa2a1c19782d10031008e53f801d14fa2a1c0c481fd0969007e00e8a7d150e234c00f8a870006032452b833a803f2a0452b8a870306000a008c01104850076011803314f62a1c002801c801b003400f4015801a0052004c00d001100a60068750804f00344274025801a0ec2011ca8701aa000a00eca870306000a00cca8300ba2a1c28a80070006025c1f6846b003200741fc83b280432a0c1bc89fa803b2a0c197801c802b295c00a401f800e01b4007400d8aae003200ec41d10a5004e0a182030ea100161c880050882165c38b400b803e03e2004ca57003900160018007000a003c0068959146e2374004800b0ea2155453f81430ac608545418515066e117408e822b00ba0b441bc80768017234c004c00309f20cdc004802115060034007800700061d4453f87930f2a002c09a80130226196a010ca8102f618da005c007001e0fcc003800f001a29fc0028751028628dc46e895914ae28342b1821500061e540048a8314fa0cdc27a87210016117415a85a3083a1de4058400b801a001c007875109ea1cac53e87950e42))) (q (ReplayFast.packedGroup 2 0x3421e8337001e25640038a3708ba145402e8a7f05a2004400280250012158c009800107360bdc27a893b0b82008401d83088027005c53e8013150e037c22e80910c1a025c3034011802e2a1c53f80df00060cdc00840178006003c0038a8300322a0400f801915022a0c00b8a870f2a1e4c011800514f6) (q (ReplayFast.packedGroup 1 0x5c53e800b11a60014000800f12b228dc383870909a2005437a4005950e29ec002818300050006543801714fa234c40f8a8300062a1c00b8a7d11a6) (ReplayFast.packedGroup 0 0x155c0018a870306001c5438003066e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800000600000400000200000000400000008a000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800000600000400000200000000400000008a000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800000600000400000200000000400000008a000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 85, 87, 91, 122, 157, 182, 205, 206, 231, 234, 243] 0x804800000600000400000200000000400000008a000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
