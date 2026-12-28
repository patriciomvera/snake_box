import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15b6af292)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1aa34c62855)) (.fork (leaf 0x20220438861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16c6d129c)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10116f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c868)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bb)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842f851) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1be36c6585b)) (.fork (leaf 0x16224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433829) (leaf 0x11a804))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15eeb656a)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xee17c2b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0x122814))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1686c929a)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2444688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846f8d9)) (.fork (leaf 0x10d197) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6704e)) (.fork (leaf 0x1da2c45688d) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15deb4566)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa25449815) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2981b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x108a0f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde19c31847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1656c3584)) (leaf 0x1622bc568a9)) (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1b235c63857)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca31461845)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a6ed2a4)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742d855) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61dc39863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b435863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3d877) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x17a2c4568a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc296)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c23817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x151872)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b616c2981b) (leaf 0xba15426845))) (.fork (.fork (leaf 0x105139) (leaf 0x1ba36c6589b)) (.fork (leaf 0x14224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1696cb594)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15d6b3294)) (leaf 0x17e2c4578ab)) (.fork (leaf 0xb215c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea35469855)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e88d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x164ec2298)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2bf)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842c851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xf61bc3686b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021f43a86d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb296)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae17c2b817) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19631461883)) (.fork (leaf 0x1da1b43584d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1736df2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x168eca592)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x10f1c5)) (.fork (leaf 0xde19c2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x154878)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x79072)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e6b5568)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba35462895)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43582d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235464859)) (.fork (leaf 0x13e23c4580f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131c7)) (.fork (leaf 0x1021c43786d) (leaf 0xced96242))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x165ec4586)) (leaf 0x1622bc56891)) (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x153876)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742d84d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x12e25449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61b43584b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5b036)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd296)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x176ee62a2)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b616c2581b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 50 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14e8ec)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10113f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235469855)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14a864)) (leaf 0x1622bc558a7)) (.fork (leaf 0xee1642b847) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea35469895)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744a81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16ced229c)) (leaf 0x1822c4568a9)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10416f) (leaf 0x121812))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bd)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1021842e851) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635469893)) (.fork (leaf 0x10817b) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15422815) (leaf 0x5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14b866)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x172ede2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b23544c859)) (.fork (leaf 0x15e27c4780f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0x122894))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x168eca29a)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023846f8a1)) (.fork (leaf 0x114197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f52a6)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1da2c45682d) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15e6b5294)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xbe15c29817) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b43584d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101c7)) (.fork (leaf 0x10c16f) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4298)) (leaf 0x1822c4578ad)) (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f897) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17aeee2a4)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x17a2c45688d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x161ebc576)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1518f2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14e86c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x103163) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15deb4294)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1642b817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0x10716f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21642b855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b857)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x63e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1bd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x17a2b45582d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(finish h)⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1616bb574)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e195) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ba36c698cb)) (.fork (leaf 0x12223c46889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1696cb29a)) (leaf 0x1622bc54831)) (.fork (leaf 0xf21642b849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1548f8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc21742681d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f4568a5) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15eeb6294)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ae15c29847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba35462855)) (.fork (leaf 0x13224444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xfa1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023846f8dd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1cc31853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61b43584b) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x17a2c45682d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1626bd578)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x420740c815))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1be17c2781f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b635469853)) (.fork (leaf 0x10317b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16bed029c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec35863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fd2224c72117d510ee5498a9d180110de5de8bec882328f42084433950229e46004419879e0f44138441584d62874208ca4104ed102e3928bea880f0c94138412f825a04bc13a4405925a2bf456644038b0a10061e583c904e10ffe4d98bf084d72fcc50c826b14390ff61e083bf04e10c364e7830c87f7124c24f83f9939e29c21fac397073a09d21f1d097214d0bc61788ef687bf0bc477a43cd85e23bca1e3c2f11de10ef61788eee85930b2470643b98592382a1d5c2c91c110ea61648e06874f0b2470242cd859a37fa1d1c2cd1bf90e561668dfa86ff0b346fc437b859a37da168c2d11bc10dd61688dde86c30b446ee435d85a2376a1adc2d11bb10d660058dd086a70b846bd434f85c235e219bc2e11aed0cd61708d74866306046ac42db85b63522195c2db1a8d0b7616e8d3a85cf0b7469c42cf9a560b9c1678d1c862f0b9c68c409d97ce027218aca6d199229c2189cbad06232514576430f93ce0c3654d8a6a86170f1c138430997e214941828388860f1d743af8c008147028c138430385321a1c4ee867a85ff3c2c78682f3928e0c1c5f842f19dd6000477642b797da0adc3d1887a85bf021403e42d99aa2354c049c69301262fca16bc6ad17d90b466ea829b1bad0b366f987a51be90b2e6f18c3f1bc9067e707819e859338041538e02830737046df8d951872365a084c1091b55002e0058dbb1b560b1c00582d505c236ec0c18d6b1af6363400582e1030236ec0c18dbd1b4636946ca8d971b1235e41788d68858f35fc61a8d80830736ac6b08c2b1ac5002e179818305c235f416a8d6f05be357c16d8d4f05960b2416682d105ae0b1c00590a52146337a005c00b19d90b1e1638cfa85af0b5c68242d185a2344a166c2cd1a450b261648d3285970b646a0418385c20b540c082db05ba36446c98d811af635ac6b68d631ab6352469d82ff059e0b2c68d8d1d1a2e342c0c18d0885ff34ac3998d2685e70b8416a81811b4e36a46ca8d9705de36346bd8d6d05e335646a88c251aa50bbe6cb8d951afe30c46c042e785ce341c13c8d0885cf0b2c68542e19ae20a946b942d583020b7c6ae418185c20b9c16a82cf059634b46978d271a36347468b8d0b03023422173c2dd1a790b8616d8d4a85bf0b7c16e82d91a7d0b7e16d8d4c85bb34d40018d3685b7350c14c8d4485b30b2416a8d3085930b341648d20859b0b441668d1085a30b5c1688d0285af0b5c16c90a32142337216cc00b19d50b5e1638cf885ab0b241678d1e85930b341648d0e859b0b441668d0085a30b4416a90a1213e336a16ac00b19d10b461638cf6859f0b241658d0c85930b341648cfe859b0b34167909f213a3362167c00b19cd0b361638cf485970b2467e82cb059a426c84c8cd4859b002c67142cb858e33c2164c2c90596427484d8cd68597002c67242c999e60b1e5f38cee80172f8c6704009801231fc00542bd801231f400542b9801231ec00542af801231e400542a9801231c400540078012315c0054005800a304400342a7800a303c00342a5800a30340034003800a302c003400180023024001429b8002301c00142998002301400142798002300c001427797d22f945fe427597ce2f8c5fd427397ca2fa45fc427197c62f9c5fb426f80162f6c004426d96d2002a135c957000d099e4aa800684cb246400142638f6e001a130c7b5000d097e3d8800684bb1ebc003425b8f5a001a12cc7a7000d095e3be800284971b1c00342318d8a001a117c6c3000d08ae360800684531afc00342258d76001a0f8c6b9000d07ae35b800683d31ad400341e58cf2000a0f1c6770005078633a800283bf19cc00141d18ce2000a0ddc66f000506e63338006836f199400341b18cc2001a0d2c65d000d062e32c8006831318ac00141878c52000a0c2c6250005060e30e80028303186c001417f800e1864002417d800e185c002417b800e18540024179800e184c0024171800e1844002416d800e183c002415f80061834000415d8006182c000415b8006182400041598006181c00041578006181400041558006180c0004153801217fc0054151801217f40054147801217ec0054141801217e4005413f8bea002209ec5f3001104ee2f88008826f17bc004412b8bda002208cc5eb001104562de80088227154c00440f58aa20022079c54f001103c62a6800881df129c00440ed862e0012075c315000903a6188800481cf0c3c00240e38612001206fc2df0001037616e800081b70b6c00040cf85b20002063c2d10011030e1678008817b0b3400440b385960022058c2c9001102be0c28004815b060400240ab82fe0012054c17d0009029e0bd8004814b05e400240a382be0002050c15d000101ee059800480f302c40024077815e001203ac0ad000901c6055800480df02a4002406d814e0012035c0a5000901a6051800480cf0284002406580f60002031c07900010186038800480bf01bc002405d80da001202dc06900090166033800480ab0194002404780c60012016c061000900ae02f8004805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2faa081c10317d51aee13c802e8633001418c4073800601ca169c00705a50e2e1c58bf08d730af45e7439387262fc235bc38917e11ad65bc8bf48d672dec5fa400980122f5234acb7517e917de5be8bf48b0f2ddc5fa44e38b0e2fd226fc28117dd0a0e1418bee88c7118c5f74361853219ea19bc0090bed0b7626f84e317fd02fe1b080bf1b92372c6e08dbf03060b7405f8dc91b7e1d546e042dd97d604d46d58daf1b360b74163cd7f0dda360205fc695066e36ac16383371b561acc34a80bf05ba36746c183350c560b6419582e70c9e0c5c68a8c171a2d1ace19b8dab0d2a2fac6cb8d9b017e0b72163cd951b360b1c16e40bf9afe02fc6c046b19d820a8475f46af97de32ac45c46ad95061b7418a433386660ce4138469d9c8220c4721464f8c9e34a219bc3371b6518ee31d906a8d2f18ec8344695866e36d216cc2d91aa918ae3158d648d2700f403083668d1714cc2908bfe8cfb41145a790468cf33d7c1cf8f608cef3a4c4478e948ceb3ec45218fb28ce73a4c44a8e948ce32a242dc8a6d12d609ca073c36501ce0d9a337c83f041209dc00282748cdb3b4432b8ece8cd73d7c4e08f608cd321e45f645318a622d6c5f8466786da30541b4466597e60ebc23383f08cc703542eb82868cc310cc538465f97d6041460a81008cbb2fbc0ce828f050511965f686ab08c9196e29781930a1119663e287cd04e5195e4828bec8cab2fbc14a856e84fb2fbc14a827d09fb088410f827089b71aac39f438f89fa2fd21acc19d0add0d3e0b5829d03850cc6328865305df0e3c5f842e18fba1f7c13942d58fb21f4413942d197da1e6c444887c859b136c5f642cb93ba276413942c98856109c5ff418194de3334535410994fe2a1423885e480170b2c32a82c9059a0b6c6f882d1069e0cc4005818105aa0b846e88dbf1ba635fc17781091b0235fc6e08dbf1aa2354c07086f317d504266ac8d6d021236046e087271ac504266bd8d691af2363c6d181091b6d0cc61988d8906b2060c6cf434f86b2060c1a78da31b72002c6e94655833e386a165ce2d1c5619541658e1c8cab0b6c6f683a307720dd60cf8e1885b70dd432a83371b720b6c1a78da48cab373c19b8db31b5637346e08c3b1b7d0cde16d8da11b3e0bbc16ec2cf1b090b6e16783311b150b3e19b86550cae0b6c16e864f059d195e16c8d568cab18ac6b3464f9a4e194c692464d9dba001c76f46479e32001478d46419e4e25fc794463f9fc212647f1463da076146c81e463ba0ce16748324637a10e0af48444353a11e0024848434f8662363c1a9862b05aa35aa198c34f0c6e0b6419846378c5635a216ccd5105b22fac0488d52833f383c0cf8bef0fc118d6046808917e62a0c5f54633891609cc4b78a6a8c632fb43d188f3110118be74982551d2918b65fa84c109162dd2315cd6105ae358a314cf591eda3dbc7af8f611ea6319c7a44627810e01f2312cbf307620ba41f8462397ea2dec5be89f10981188613b82a504e9187e5fa8b8710962dea30ec2fb06660b8a30dcbf513b617ea30cc88b1112114230bc9cb180118565f889ad136e19143098277138a3002309c9c3139209da308c5ff0d961b34139460f959e32f4568460d942e2fca305c20b17fd18261d683a504e9181e01e83ad06cd0f0e5fa8b75199e2dea185c3c3061518166568b228b17162c5fa460397e20fd413a804b090d18065fa8bad16e909760ce85130389096612c825d103916765c4859d17e917fe3a181eb0bfb1d3c13b45fb970a2df22fcc72317d517d60c9816903e607222f9c12f04ea00ec08345f192e225dc13945ef8182031413845ed896e12d413845eb97e212641c945e997e6287465e8a1e83d71d0c0f5873e8bcb0fd41b345e394322fca2efc08f01f9176e8108b0120451736208841d0b97293452982768b872fcc13b86810822287a2e0c23d184209022dfcbef056216f60c784628b772a545508c00891727cc24545b993e2259c53645b78dae27cc53645b597de23d442d88b8871b0e345f845b19c8e39722d7caa314ed169e34f887e8acf1e842b3457794422fca26ccbed11fe1a9443084d88adf09f45f74567975e156e5778cbf15e5155629a838e8aa7413c15790508a532a2429445519f6210bc7d944a3919e128a2a7c3b30b1115367c18f988a933fb41548fee8a0f41c42834547895616122a1cc6b0b1914b64418bec8a532584252450d97e214bc1c642b9857241ea283c2b920f1141657d8af918011266556849917e113f62c78c510b0913d627a874484ff2fbc13f8c4f04f513ce37b870109e613d6642874689e71bdc380874489b313645f644ed8d9619ea275c78b04ed13a65f8852f071d13962cd858a899b2ee426642b9a0ea0ae483b44e18f462bb226dc8ff09b32ebc266c7a310f113264b48a6e894f27bc25344c78e7e324c3a044c190c2217c13944a793da09ca252c6d1154629ba251cbef11c6128610a827c84bf08bc12f8276893f329440e449b84fe2fba20ac41517e509ee13d8bee892327cc43086d70cf5122e4f88272890f2fc41c88c5d07190e461c88bf0890b0ae42df428597de0ac41424481850a2fba23fc58917e911c6190831b04e1101e196840688cb2fb45d8887888c70a14629827e88bf10b4214827488af26c465f89b488a72dec5fa4451937e26ec13b444d975a) (ReplayFast.packedGroup 6 0x1ec62cd859d0b0d1ebe49387148bbf2fac14e85de8f5b0ba417147ab86020b8a3d4cbf50b3608742c547a797e6166c04383e88f2b2fac14e80830d7d1e4e0f981f708bd1e4625984b104e11e260e08c4103851e160f981f704e91e0e06a848f08c11e064c6898f159516d6150828f0b691dfe14e816703851b865fa8b850b0d06ae01a81ab0d750cf6370836086770cec19e82708e5724fc37b421b8436059c11d4727950a11f45f94723950a29fc5418beb0a2600fc1b347219f7a3efc2a88fa51f0e3e4238fcbf314fe178a38ecbef0fa504165f5810518461af238dd005202d0f1e7fd8fd9078d1c667da8fc68e2f3e347d3466f9f1a3e82336cf651ef50bfe17f8f4e8c9b3ce47a746418c9a1902327ce991d5d191e74c8eb4875b0eb4741463d9cda3a0a31bce6d1d110e9e1d38e5c833f067c71c462b9c4238e2310c19f1c65185e7108e328c2b17843908fb68bc30ef438f8fa2877b0ef438e8f8e877b0dfc38d8f7c86ff0cac3368f6686570bfc3238f5085ff0bfc195837f077a3c0217fc2ff1e750cae2f0832b0e323b1a2f0c5dd0e2e3ac22eec5b30c9e3a6a2d9c3ad0c7a3a121d6c3ad0c6e39ba1d6c3a70c56397a1d3c37b074e39221bdc19f06f638d216fc29900260ff416f419f86b6067c711402f801e003413c805108e200ba1d2c3ad138e27341d28620858b20dc100866e85870b1416144bd8b6612f20bbc5b302ed027e2d9809e857f178415f420f8bba083a167c2cf0e550b9e1678daf05ce185c6e3435b859e0d6c30a8db08c771c8c31d45538aa61c9a3bec7230e4d1dee80f902c8ef340748164777a03e40aa3bad01d20551dce80090108ee34004807476f9fa20f7a3b6cfaf1f851dae7d68fc28ed33ebc7e047679f5a3f023b2cf831f351d8e7c28f988ebf3d6c7b8475d9eba3dc239ecf5d1ee51cee1d58f4485e33aec17847399d7a0bc239bce911d491cd67478ea48e673a4475347319cca39e2397ce671cf5002e0058e548e5b002c729472b9b5e0d6a167c72b059e361a395cd831b390d4e83f8352877341f41a943a3a0fe420a1bad07d210502fe05f8e3c862f02fc71d400b817e002c71f42db862e389205fc72b06ea0ee41d180bf05b637ba395c3171c511ca618b8e2686a742041a942b9a0e60ae231dd0630c751c9e830863a8d2f417c34b4725a0ba1a5a2a9d0390aa51c8e81b85528c2740d4309463fa066184a2f2d0310bc90f7e7ef83de879b3f741e645499fb6152431f8fe68a9315247f947219f3e1c7e7c5871d9ef21c6e7b1866d9e9a191e17f8f3687573c1c1d543a99e0a0ea21cacf030729190677f837e85ff0ef432086471dfa0bfc78746478c8e3c72320c6411e550bc676682f086bb3b2c1ae43359d920cd2326cec506550ef638c83bd0c9a3b0c3368ed28c9b193477047199d5a1c5e74b864f9d0218f673586379cb618ae72283a79c620dee0cf8e1e86b73714173419f8c2e067c1d3837b1bce370c1ad419f833e384a30bcdad0c2b360c6cc42d99a2e0b621f1cd1505b10d4e1f183530c6e42321a9c35321290f8e1f186150c6e422a30ac3532125154e2a9904d0c7a410a2a9c55320ad184e309904b0c7a4102309c55320a917962f290490c7a40fa2f2c55320a50f7e1ef863f1fd50f7e2a48ff6879b0f3431f8fe8879b15247fa43c7878e18fc7f243c78a923fc21d5c3ab078e0bfc78b43c78c8e3c921d5c6411e650ea61d483ab05fe3c521d5c6471e450ea63208f30872b0e541d482ff1e250ea63238f20872b1904797437f86fe0e5417f8f10872b191c78f437f8c823cb2178c2f106fe19b476d437f8c9a3ba21aec3df06ba19b476c435d8c9a3b9a19ac3cd066a19b476b43358c9a3b92195c3c7065619b476a432b8c9a3b8a18bc317075602fc6f58394862f067c70b42e785ce0ea41bf835d1bd10b9e0cf8e1485b30cd431582d906560b9c18b864e836b3f5c7ea81b51faa11f47eb41b5950a2fca07fc88717e2222c44688890c2a24ec13b86451362184c30b40fd97d600fc07f80fd06c6307c30441b3836606d405785e488072fd42d684028e2b00044b7894112391c4e5f7819d0ca919ee14c86810cf51a2614c86890cf501f614c808300f91876000861c8bf717ec5fa44ed853202141da807c82c30a6c0d1817302c1124614c84ec865f0a64248430f864e0c7c197830f17e10aee32b82ba8e2320dc1008dc11b7e1d6c3aa866f028a2faa385c42118be108a313c0cd0532026c1da82130c4d179e03a8067083d163e0348079083d143e2128c29083d102e5f5871f1916102a236ca6d193229d2140cbef0ade311414042bd88da0af428785c70bcd071e0e28c3d038d16265fa858f18a6162205ac2a5016916362c68bf48b0b16145fa47098b1e2fd2383c88117d91c1643e8bec8dff21fc5f646fd90f62fb237dc00712210fa61f48bf28def000448e46f5800a2572379c9ad17e11bc615e85e6820304045f546ef8e3a2faa375c71f17d51b9645c8bee8d930a9436446d994362fca0bac7a517ce05d204ec2d701390b8e00082e28d9b28745f9445788ae2fc2365c9b717e11b1e4d78bf08d8b26c45f844a9853605821f3c3e717e50fae1f58bf287db0fb45f943f187e22fca154c2a909510fbe1f78bf28d870a9c3dc46c1853201f207dc0fb17d504160828bea8d7f03f45f546bd81fe))) (q (q (ReplayFast.packedGroup 6 0x9da4acc85b12af2ec45bf49558d0a249c13949538842316c20f467b97e60fc461183ea83d32bd46508aee81272fcc0f4867a8123024404949518a2624da4a7c38d072214c41798aec929b29c418a85ea92972b3464d8ad29293216c5d78b7e928f294c3dc893f800610e413a4937807e070a2bbcbf3124e2e142bb493581d203ac333493392861bda498c167053a08ea495c203040e0b22189cb59062524a65d68b7e924702341f6491f975e1a5248ec6bf00de1af2104ce411c86080410482748f670ec417487b30c4917f63a685fc8157070c05581c492372fd45d7862292331d0c6468746922f2a245374915847602b411f491385d60db2099c6510e8504c6098813317fd05960b2816f09510c061d883010f5903b60768274916325cc4584911806e243e0cd81c2826b060c47d81351b5524365f983e718d20fa2485c59b07d122c655186e914d5111e3938499088e29d243ecfcd0eea0f343be81a70572402c45990190a0e409c31f8724903f0a9c13b467d97e621f436c435b97de1b7435742db87c622c2020c3e317d60b1c71782db1c6e01046cb8e4b1c9a390472186170e220d6a0dac67d036a3fe47b78f811ed2207a40bc67d102d18ee33e863a8edf06d43b743c79ff206d41e345e58cfa17922a4c1b50a911ca61f187288c832084320439590420e522eec3e305b2177475a43a990420ea239dc8210e750c5e1f1831692130f8c16d419f85b20f8c0cf40bf87c602fa1dec2d910420f8c1de8fa086570f8c41082d906550bfe16c83e310420bfa1d6c3e305b20eb22d9c3e305b216ca2f0c2d910420f8c2f0437f85b20f8c410837f1ef5188616c83e30c41241616c83e30bba3aba1d3c3e305b20e9a1bdc3e305b20dea47dc3e305b20d6a0c1c3e305b2060a398c00b0e611cbe005872e8efb19f43be45538cfa154a309c67d0c2518fe33e863e8ee73fe43b947719ff21dc21e6c1b507990f7e0da8fd307bd23de7fc8ffc834f3fe47ff405b8386016c0e441a38346069c13848ef97de0a0c61b8480835b06b40d7827091db2c9c5958c0091d705e432185fe91cf25cc5f848e5918e0aa45ff48e3852a06740e148e18db232e436648dd93c2278c13946b5975e2e1435a48db806a1afa46ccbf10ca22d6437948d59d26094c74a403b873a00ec1b5432386460ca413848d397ea216c5d886948eab37043aa8dbe91a31ee456848cd8bb6409a465ca830db629b2463c39907362ffa461ca9b14ed23061fa82f70725040e5f586bd1842040a2efcbeb007e11ec2ef48bf97e219e47b648bd85721c9428388b291771bf465786689173032414885d7050114ee297853b12d222de5968b22916b2e14396c9271595002e1f1872d001620f4717400b862e002a1f1cde302d6379216cc3e300860b62459d08506a522c616d80be91571b8c352836091530674453c5250a1122965f580c5052a00cc35f48a38d3a38720f1c19b1105077e0f181df0e7d012602480310d7511ae393846b08d9228637186a50e91203e5f780bb101d15565f883050aa9226e16b86ab083d225e5d78b7e912b126454f842491270be4214850e826b370409a8dbe90a7214c579489180a62a8c5f840cb81960324536488f860a1234212488d8dc61b9c139488780a2220e01986ba83171d140c5873e8dd7322437548818ea21d4c600487f8e9a1a7c3a4487d991615da43dc2770c8a17fa43cc74d0d3e1d1243bc5270a111246352849090df251457b486d97de06a4158827e90d72fc45a986510de521a617e82e288fb11f45488bf290cb191442a4863806e1aea42ac6ab098d01fe04b807e90a7099c57648518eb21d5c600481f9efe3e5c7d4881e909f247c37b484d8d4a0b5230cc4131f39169e74988991d290b9e7d28fb8859f2fb422886190b4d060e167818305cd2116045878480830f8c02082d890873da4080cf3d1ea5016608080590d7d20f672081fb1c8510fe7d8843f1f6520d680390149067227413b48319c8220fc721482f9cd239c2416c3050b5a1092415ce93113a3a522e5cfb10b963eca0f4c22503d21b32115c5770456178a414c211042609c224dcbef052a063c24d48279c8220dc721481f8eda1c843b78fcd0ee20f3440f4825910e20923f5cbed11121faa0a5cdc11b7e05140a58274904b223460048239f523ef203fc07f0d81208677c82ed1df5207e3ba8fff102e206e8058819a032409a40bc77d0c7e0ae439283750a0e0ee2407cbef052a16fa406c88b04ed202e1598bfe901339c47434803954e1aac328873e90031a0c1b047ff97de09ec62184de8f772cb43dd47fd8e9a1a843a247fb97ea08543fcc59b09c5147628e85088fef1f6c32a428d97de0a3415584628feb2fb43d186ab177219a23ddc7b90f751bfe37f8bec85db24c41768bf28fe729f454585048fe32d0c5938b228fdf24a438a47ed8a2600fc1b247eb8f361c1a0a7c14f029a2ffa3f4cca70dc91f9e11885e88fc31a7c3a6874a8faf0a8414786e48fa71f4c3e782728f9b248449b86f682e7059c0b984a88f97059c0c684a88f8f0a9c22f471f97e61a1c5cc871e8f8b07c411787448e3f2fcc497871e8f872fac346874d08911efe13b845112761b2a3ddcad315a224ac3c682768dff1a7c445852d19461bfa3dccafd15fe09da049c09317d51ede0fb87b5807a071a3d9cc2707dd) (ReplayFast.packedGroup 6 0x72a298c5310a4a2bca584cbeb05222472583c6ab03152c165fa83fd0ff12c0e0d086b4946f0b5c1798a37092e106a577c1f903ea2ffa575c68506c12b9e5918ca895cb38743158e4b1c9a20f471786168d9b2fcc54286cc93030b2c4c04ae38766275c4c08bf295c32ed40044add975e212c5c38b7e95b32fbc14788290add2b565dd85ad15d92b26376848b14d52b1e4fe8ac59f723eec33a8f9d0cdd21d65f782910bde15ba439c87510e52ade3d18b4d15d921ce3cd8873156d2b0e047823a957f0edc4ed8bf2957324b433e4ab78bfa1d2255acbef052203242b74ab391ba1c62257cbeb0d1a1d342fc44ad895a12bc4a74ab1954e2152557c241184e090a556c45f15212aae4ed8a8690db2fbc06a886c9553279c54f8a6a95330a3c2fa4a939d26093c74a4a9197e60fbc61383f0951f25ec4be84c0951b2fbc2b78c3305052a1e5c28a5e8e671ccc73e8e8a94f717542f6858494d32e1c5654a678522299610a828694c71264551841b05f62fc252fcbf50b0e32dc2fb47719b560b1c0c1476f8a0a30045c78acc834f1dbc0d343df87be069a1cac3df0ee10cd619a8394862f0c5c7274773817e39420d3c1a70ee529760d3900c875715247da8fca87530ea441083ab1e8d28361d48f4291ef0ea47a045498a9223da1e6cfcf0799253e06b8a0c890f121c4a747bf8f7e2fc21c4c55b17e22bcc5778b5d05e60e22466c1711199286600a8a18924324e44904a5b82b2055416a4a5982be17c417686f6936b2fd410b891e91d7123424c8a48910f0f144da47f782e223aa35ac0b9110d0efe35a8bf4831b1f543fb4173831a05ca0d5c32d03550b7e00682de864b12c41df4301864a12b4180499393262fba470c8e117e5078e06281e28d37212433f869b06c11fa63f48bee8f5f27643d7462b8e5218aa52bc65711ea118a525c685065f1aa41974a4995061b445384a43803e006422f48bb91762fb251fc97d12f609ca51dcbad0bed28ce25684af04e128be5fa85ed09c528b626086b494572fd42ea84e2945317b41714a21970a2fd250fcfcd0799287602986ba943714643784a198f2221a250bcb850bed283606c82709417274c5fa48cd8f721e34566487d93a2250c38c473797ea175c2c546b1842a15f6148823e8ad7175c4d54493892611821fcca8307f10b6e06680d104e106263b7877080a301442ea8a1480a3282c5f88c6f13ae283453689690cf23cd481788cd0f8238740c4816712fe0144734857d1cae0b6c7318e7514e212647a590030abe30f403a80671eee15ac7e2857f20b61ac475587d48d630ecc7c38a9f11aa39a439887370d620bc439d875f0a9a10fc1528f9d083a0bcc18287670ede2d343b8887d1f2a3e047b68f571e820ea41ae8eb71d423a2c7468e7f1ce21e8c7308af11c9620c43dc4a1597de1f52028c9091b0238dc3158e2f030623ec6d58d950802014405c819111050b6e70e82db1212393c728883d1c5e38da43ec5db10f928461bd83a70b6220f47174a0d8afa157c0c48c3d00de1c9c31a89a915060ecc5f94a0b8afa157c0c48c3d00de31bc4eb83150e4e18d44d48a8307662fca4f5d0031f263eac7de8fcd13d528261d98f8680cf019c035823e940f2fac044865e940725bc4ba89f893ff3ee44fec8f71f9215224f5c3cd034e402c3bd88f70a9227ac7e4407580ea01ec11f406f80de01dc11f49fb97d6112464085f890fb3ec48368f9d083a3ea41828fbd202621f24fcc85910ae09ca4fbca0f14262b2a466c021003e052c3aa8bea8ef7400c803901b0ef61df415c88b30a0e1c94466863e93eb25cc5518a6a93df25cc4d549eb9f721c5c1d98f869243248437b4719924e1bda2e0cf5f18ce3d821e3c719078d06262af857d03121704038823b051e0a744f545c18482170414789eb97d61b745f749d793be0ecc5f941898afa157c0c489df13ad06260c4807104820a3c5f787d4831315f42af8c6f076608ec14e8bed05422fac1478bef17e62a0c536818917da08ec1478bef0542216435741898d5e215c0c4897b04e5275e1d98bf293972fd42718c6d0b191b165f88aa30ca21b124e4caa30e7d271655189c3950629da4e0c1cb1832072236fc99f04e625ec5354135826a1b7c6c081831b561d5405d8d9511f504d65f58d970dda360409a431196960c424ddc6d70d0621244cd49b7832e066c13849b587662fcc4ef86ac936703ac13a49b1847601c412049af97da39f433b8e871d3926b65f58d97026922fe39d8eb70ebe0d742a683a90ece3d043b78f570ee23db43ba8f810efa3e5415c8fa911663ef42838fcd0e4a0f3431f881b834e206a314c629117d26ae53a8c9714d526a65f5803f053a03ea4d2c3bb1343166c2c844cd899a2fb24cfc9e513d209ca4cec97b13ca29b24cdc9e90d520d824ccce931d2a19cc44f8c00877f0efc174831b10d104165f580bb022204124cbc03506c926567518e7d1d0d264e1418c2f04f526463dc8af2931f2fc41778c5b071926365d685fa93170ba41b7498984e217bc35d45a78b4e20ac13b498793b626065418a6c839b059c0e64979852a07124bbc36918b20d9a101c203040e2ffa4b8c0b7017209c24b6c47717fd1a4e073869304e925ae3938a7092cb069c8054961860a143a0ccc19912a1257e175827481f303e407b823a92bb31641f6495b8d1a)) (q (ReplayFast.packedGroup 6 0x18724f5c7250a0d26b64e78a9f14910b1e16389ac8ec72c3c5d5876291672eac459433b961e2eac19d485d90ba0b1c5084817975627aa16ccb0f10ba0b1c16c477b97561dea0dacb0f175606d23b9cbab102d19b6587866c8bbb0b1c42e85dc8ecb2c3c3b2454d961e15320cfc2c7033d0ef658782c710ba1dcc1de42ff858e217417f43ad858e21741d645b3858e21742d945e1961e217416387730bc118861638620920b0b1c42e8904874f0b1c42e83a683070b1c0c145b190ba16c2398c85d0e61002e42e800b1cca39ea15ccbab0571141e5d5850697cf2c3c7bf4be590ba398a5f1c85d1cc12f865878f8097bf250438c437f92e60dfa1ffcbf112761efc64383fe97bb1e845764045808a1aea5edc79904c6243a5ecc79915fe243a406c88910192f5e54186dd14d900be01b802e97ab2ee455b40d3806e034a461caa710d50dfe54186dd11850cae42e8b0f058e0cac33685c106fd22f65d5855311792f4e0b489c1015e09025e8c59d178a24325e7c03f01f52f360b58acc97973a7c734863c96872f145a14bc996160e425e3c51b038924de28d8b2f126d2f165c2808f17e529a63c38a6897872a8c4b98a6e9783191c19a4bbf98c20d8a5dec499153e10725dac27507ea0b941b54133954604ca02fc07900be26ca29bc495066d137626e8537164505be0b78163095117067a485c11e952eae5f6906d177641ba397c85d1cc61cba4cace8d1329094e129824f04e92ea65f68ba78b5a2eec55b485d9cae396410bc21717de21745f64ba3807a0e744bb497592ca40624b7c96f12ea09ca4cbc47b132d2e8657e8ad2973b193c32043c78cde0f1a5cdc45f07660fca5c7c273133e1bda1bdc2c71b561d541bd48fb858e23ec4d64b8994fe2df6165846c96f723dc7ab4b79965a2b4a124c3f50492231a5bacbf30c1a333436c48fb8eaa23ea5b3c6ab14712cfe4a7848d103525565f9867d12aa17a24fdc5d71569243e5788cc115e5207e0b58aca8feb2fb447f87f488932fbc1478bef042a0d62021c5f9089227ec02182a103852006019890e8f6310e4526881e8e0310b404c870a8c133d7c3048f6088b70cd474e8eb2862b116c5b38b530c0a1f5457382d517de1f6c3ec870117da13044f986a516f62fac3768b7d0dda2dec5f5880116ea1bb41b08091062a2cfc0b387b116f20ba4575890c96eb1ec45ba4b7d95d62fca380c45b05aa1b8c3804b7b81922dba18ac6ed0e4e113c18a4b79929e2dba59fcbeb01922dba380c7d908b62fb416a87d50e0213044f98bef17d60a5459f803f0d7e02444554b77876209c25bac28f0a36070c5518a6b14ee0ebc3938a83006e22ac048823b07d20ba44144549876615225b9cbef042a175c546470195461f6422d8bed09820b544f98a770d4a23fc45587010ca21d2a5b7c88d13e92da620d8c6908390986130881c96cb2dbc34a42f988be09d417c841c904300dc138461590721bea2a4c45f1126108404c827487c71e8c57b42d98ee615241f1882105b218547e543358ee60cd2320c7730c810d763b9835c8e731dcc39c42f18ee60bc2195c77306550bfe3b982fe86ff1dcc1bf4ac9975e2ada4c1c8ff17d9116e0af81590faa2fbc551860516a62b9c3ed898317d62b2414a851b16e602ac4bc845b165a1812564c0c91591116e5f78beb052a146c0008b6508de247422d869296cb2fbc5f582950ca22a8c28d89f116a62d945b44b73807e2faa4c1caa313e226ac3688a770e4e25044c1445b8652116c22e8ad896df32cc2fb49c58da227124c1c6510a3605745a989b914b21bdc4c18b6e96e32fcc13a845f05d60fba5b7c65116a621ac4dc831d073e0db25b5c59d0bed207e40f827496d31c544a082ed1372260c07e4b6782b60b525b2c72712e612942368beb13b62d8e23d8bf296c32d2c59140a5814e02940e440d381a6013c35d484587e20fb4175884496bf2fbc10a829115192d762cb86f092af2fb447f87a30d3e22ea1dbc3b713be2fca45fc499112a01b44d9433b8ee639dc3998e8b05e220bc45f406593ce255a031c06300ca106a036c42500da106a185c30b04e20cec3d5481b88ce0ebc23047639e7a3d64314873d1f021d8c7ca87671f5206247de8775143e206c40b46299eb218a25adcbf513ce1a525aac15f02b60b525a7c21d0796026c03e48b39f223eac3b681890eea1df415c88b30a0e1c9431f90272032259450f8fbd0e422d1e33a8f9c905f3a844ca8677105d2d163d08bec968716745c3823a967f1c9c237847b14da276c5f949cd9ebe27347b0480391fe200a59ec5990de12cee47f87a3110924a65c289288fdb1c9c53f87ec96731c9c1b24415882a2fca59bc00504ed2ae60378a0692b70224083441592b6105251ecbf3147a2ae259ac7b9127a2bd2274cbf107ea13a2599c01700221002373c97d0dcd2cc64b48a7f08d92ca63ed8bef051e2a32177cbf10726306c1774b2597e214d402b86b696432fac1488beb025a281a58fc48312d92c7642588968dcf1b9c554430d92e60c323e1cbf5157e1a52257cbeb095e32043e14b1b95562fd258cc19b005d1dce76082a11d7d02fe3b980bf162a38da05fc0bf1c9d2c567208e43189a38ba587cf771eea0edc4ef8bf28ec316745c283ec81d72fc417a842501d60e423adc75b0ec209da0f0c1e104ae09ca585c0470056) (ReplayFast.packedGroup 6 0x3a74759833510862f9c7cb8fa90eda1c8450f83df0bb61dd43be82b907460d4c28387250c7e409c80c900312c9302e17d841a967b00f41ce8368961f36545f58dab0eaa0eb2530cfa90eda1c840c48a1f0eea259445ed019204e18fc45e49b597ea2ebc54783c290332c6c5f640078faa001c5f7453b92e60c52003c0070bae2c6c5f64007800e2c6c5f642e385f60b8a22ec5a50b2a162a227c06d07e90db614f8b3c800f001c3ea40f390862f9a003c7db161e2fbc147821511de15bc09e845d089e001c02281d70a76302a003c7db17d62c3c5f68bef051e08542b7844f08ba23bc09e8b7315062d3400387a30fa21f6432b86d1042a0a3c1e2848d12e625ec5308b0d147e1fdc43c86850d4a26d439f86530f72183c5798af102d62eec17989c10e6e0e4405985991031001e45b86d10c0a1e8c09e8b4d0a360db453b80f3152e2a9429f854b058623b400382ba98170a3c1e2848d138205a40b3894f05f60b8c60483f500da15642d28a1b118d30261b68c1906d523b659588ed0a0a2e9457948198b2a231a3b9c77512ca20643b94663851e08543314b7397de0a3c5b94b0f97e2237c5f54ac5925e2e1411541aba0422c0481140b99f263e945628b0f1f71013e02780b903551eee5cc87ba89f313e43ea4a11942209c25c5cb8b1639301e1e2846f019211825cbca9b12e629d25c8cb971722300217fc2ff0cf219b2602c64d0cd91fb606486ed13e913ee5f78215156913e65f78c05042a010c5f58bef09f213ec27b865501921fb42368b16980b2fb45558bf4936b13042484939842a26d45f64639947e261a205c6390e9e102a427c939109d0c2e0e8830a85130aac144828297f324bc306472b90b21caa4f0c38f078a2782571c3c515c5010e27b804317f22e145f68b1b180a1b4c36e8448980b276c4c38a8f112d2fe660289d913ba2fd45fc84f708920b82602cbf917ea010c27b844917ae2c5a5fccbf913b2277416a4bf98da6010c5418a6d162d1876717861c97bf05ac30749e192e624a65518a72808724a44ed804286170c2c12c4043808624a45f684f713c2112458d49e1970a252249fc21710b615bc1478bee90873d2c5f88f350cf2210a494c04309ee2fd43ea84488e571aa457546638562198a1abc357038d1876310861c8dc3104434685e88c27249c39544e78c2622f2021c04309ce24a455f83c50dc124a627383c517e9234606c882889cf010c2738b8511a2276c5bf48d189ce2ebc5f648a3887e09d421ccfb108723eca43bc21904c116ee4e9892889cf010c27884e709f213ec27b8b4d17ea0e3c26985bb0faa2fbc06b80d9051e085432e865717da2eec55b87a305e6214c57987070cd20b8c57f81f104e209dc0b386430f82207441f81c88c3b16c4451885c8b7713dc5fa81ef0faa2fbc10a865c86ff273c1bf430b82f205f4456425990f221ea12bc5bb14ed079e7d88fb3087e24fc2e541d182e205ec45640a58d0a1242021c459042e0c2c27b865d0cae2c5c4f08bef01aa010c5c286d3169a2c4412b87d9147a23740e889e103ce1f0410b830b09ee197409e8bef051e036406b80d509e2139c27d861d04e2059c25481c9014a02cc43b41d197e2194437b82d503a21d243a7874d0bfa09644684ba982ce09c251ec92d1741278602189db0a5e237c5f846f7924e250437b4415947a1052293c9270bc50c2e021885b17d9079e02186d309e2079c5f780d501ae0364185829b0a4a2fc4293865117de085c27884e709f613dc5a6865d051e059c32b84a917da1e94430887f05aa207424f85f113c21f340e48ad5906e20fc13b41e78086216c5f64043842e13c427b80430b3a272a0f2c2a1119e2f4a021c21709e213dc02189df03ca079c27b84f113be16145f68bbb156e099416a441982fa05ec2fe8749190e21e20f3c2170b0a16b45fa404397ea0f1402140a99d26094c74a4043808606ec20c84f709e2085c2c280a917da2eec56a8ab6815313dc10b84f10b0a04dc021869103ce106404884fb17e21f545f7865d01aa0a3c30e894f02ce02a42544ad592820b52054c243016202a443bc2bb02ea05dc16048738bfa1fdc3218c8f0e91215e51f87cb953e29da20ccbf5042e13c427b83c50831079e27b84f1042e010c34681bb17ea1b4c27384f909f62d3443b852f17e20f142c2885717de197443681e717da1f2c5dd894f115a0b8c0bc864505e621cc56a485797da215c2f88ba902b20b825d4cbdf13f122b63dc8af50ab624ec3cd827688332fd42d6858480872a0c021426182ce12a2021c4f709e2085c5fc80d901922fd436984e709f213ec5a682610086059c4a784190b0a0b8c1798ba880871fe45fa804315fe1e645798bed177613461e2838e84c313dc27882170ff22fe406486d309f222b432e865709a2059c293852517e2194427384fb169a010c5f682590f2e2c44130860e89a303645fa894f0832161426882e297f32a0c5fc4c0397720c425fccbef09ee13c410b87f90bc6249c5f6885905a927163cd855a8087010c13585fc8ff32fd41dd87f891bf25cc4e248d791be235c60043ff87fe09da022cbf917dd00c6018804497fb0bfc3364bfb9f6210d47d94bdd97ba09ca5fcc28b05560a0a5fbc8490921271e4e3827697d3273c54d8a729757195c55846bb806e1aec1bb8368961f15447c34a118802)))) (q (q (ReplayFast.packedGroup 6 0x23ec5728be320263e7470e8909017e2f94397902f11be2fc47a58c1d11d619e4236897f022e0ecc2bf8f8720b6400c2ed833b1f6210fc21c83f70f0a0e4457589c0822f2fac00388190126237c5f69013205e176c60d905b1b2a23ec5728be317da387448480bf17ca39dc73e8e8b105e3aac75b835d1e6a23dc39787330e720ea441e8fc517d62a0c5f88f4b11d619e43af8f571eda2f843b281170b6239cc59e8eb3066a210c5f3900314c12c2e0f7828295d705a41fa48bd9cfa2fb46ca8beb1b562c3c3aa89050c9e19dc734411797de063c1478d9517d638741bd85bf03ba1b4c08b89c114da059c4bf82db05c603742b4841a8e4b39047218209054a2b5234dca8d0506270405982ba8a9739cc59e44bd81ea02cc29f82bb05870b0c2a5409390322d341f0809312d222da049c0930fa90f8610a8bef0fa90dce4b2905b1179024e0038beb1506024c23641378ac22f4a049cbed026e176c8018f351c3a242405f872f17ca365447d8ae517c639dc3998eab05e21cec4b98f4b17e219e43af8e2f0c2e001c7e29013205e306c82d8093037e39042d88e73132a3adc1ae88f71eae3db45f0876514c22f9c4218335167a3aca049cc1b20b62fac4bd85db0fb6400c79a8e1d121202fc3978be51b2a23ec5728be31cee1ccc75582f10e7625cc7a58bf10cf21d7c475897f17de0a3c71786171032001c7e290131f3a40bc4e0837307663e1c049854d132a3adc1ae88f71eae3db45f08f9514c23ea45f3876d1086062419a87751d661df415c83a306a6141c392863f204e40644b28a1f1f7a3ec41fb8aeb1cfa304a1b9cb4d0fb6306c82d8beb12f60b5436b85db20063cd470e8909017e1cbc5f28d9511f62b945f18e770e663aac178873b12e63d2c5f886790ebe25fc71786171032001c7e29013205e0dcc00f8023041216c473989951d6e0d7447b8f571eda2f843b28a6117ce210c19a8eb31cfa304a1b9ce7d0f46176c5f8867917d623ac7a58bef051e3aac79a8d9511f62b945f190131f3a387448480bf17ca1cbc81783e10f46176c5f8867917d623ac7a58bef051e3aac79a8d9511f62b945f190131f3a387448480bf17ca1cbc8178ba717760bcc5798aff03ce0cec7c3859b06e62c2c1ce839087c312f40018b0b073a30241c882f315e22bfc3dc81e70d360cec1f08f86967b39f44d78e8717952bae21f8bf111460fd45e44a619f3a3e5c53043e18b360f8411d44bd91d63e745f2872f15d6228c7c3833a86e7117c60b4137826e2fb20dacfa513fd024e5418e711ce639a42d8869105aa2e644248e430dae024c1358ad4826f25fc4b98bf1167a19e45f588eb1e9625ec5f7828f1d563cd440c80071f8a365447d8ae517c6404c7ce8e1d121202fc5f2872f205e39f409b81692006228c2ed83731f0e0cec60d905a826f04dc5d78a8f170a2dfa09bcf351c3a242405f872f17ca365447d8ae517c639dc3998eab05e21cec4b98f4b17e219e43af8e7d1d1620bc75b835d11ee3d5c7b68be10eca25fc59e8e2f0c2e20640038fc5202640bc82d813707663e1c7ca85db181a304c7599003066a303a09bd05b1e6a387448480bf0e5e2f946ca88fb15ca2f8c73b87331d560bc439d89731e962fc433c875f1cfa3a2c4178eb706ba23dc7ab8f6d17c21d947178617000e3f148098f9d205e176c25e85db20b61f6c79a8e1d121202fc3978be51b2a23ec5728be31cee1ccc75582f10e7625cc7a58bf10cf21d7c73e8e8b105e3adc1ae88f71eae3db45f0876517d623ac4bd897f1c5e185c40c80071f8a404c7ce902f026e304c759833510862f9c7cb8fa90eda1c8450f83df0eea1df415c83a306a6141c392863f204e40648018964826f2fbc14789c101ea2d3409b853f0a8a05dc73e8d9511f63874717861715ca2f8c0ba8bef051e070c01b8bf1167a06d42b482e3095209c414c82d4897b12f46098eb3066a210c5f38f971f521db43908a1f07be1dd43be82b907460d4c28387250c7e409c80c900312c912f64bf897317e22cf445185db20b62fbc14787db138203d433c8beb11d63d2c7558f351b2a23ec70e8e2f0c2e20640038fc515ca2f8c8098f9d121202fc5f2872f169a40bc0da8119200614fc19d85451f0e12f42cd845f08fe109417d82f5097209d414d89b1147e1a445fb4c1b975e2a3c410cb8516fd0dce0b38169167a2d342cd83b308be305c212842105f60bd41b9827506d2025c4104c178f462e9c5dd82f315e6108c5808c1500ce1a445fb82d4981f03cc4594c0da0b639f475590131f3a2f94397902f1146400c19d4aeb8b36117c212842105ea0b5c13a8aeb109226c2122ceb3066906d679a8e1d121202fc3978be51cee1ccc75582f10e763d2c5f886790ebe3a2c4178eb706ba23dc7ab8f6d17c21d943d1905b17de0a3c8098f9d169a40bc6068ba717760bcc57985db1602400c0da8f531e7a0cd47598c131146091419d4c0d9e6a387448480bf0e5e2f9473b87331d560bc439d8f4b17e219e43af8e8b105e3adc1ae88f71eae3db45f0876520b6404c7ce902f181a162c451859b181d09167c3859b08be108c60a808d00d6091260ac27507ea0c62609c01f00462a4c1048e9d182316c47398e86981f400c7c385db0675020604086c081db109403680ec981b416c75590131f3a40bc00f8023152608242d88e731d0e) (q (ReplayFast.packedGroup 6 0xd7447b8f571eda2f843b2849117d62a0c36b8a710d0a3f145f888eb17de0a3c755802517d61b5c7e28bf117de0a3c755865704d20dc458c88631092194c73488a110fe02e43a7838303950096231802501a20e441ce8bf71cd202e40e58169078622fa248c56f05061634546838f004a16742ca8dab14120e440498a3d118e1d545fb8f95073a02a439280b30c3a39a47d48b0f05fe072c2a5876d0c8e05a40c48335114603cc40b43c380a20fd21c1c7b917bd0de62008a1904e102e65f886791e6a387448480bf0e5e2f946ca88fb15ca2f8c73b873305e21cec7a5875f1cfa3a2c4178eb706ba23dc7ab8f6d17c21d948018e2f17d63e746d587550c3a152c31e8eb3066a210c5f38f971f521db43908189143e25943bd89fd017219b43268641117a193c72188d510560b121b8c68509210cee7b48be682ef00fc4bc4007800e05da181cbf5175e13041e141e386e20d8a0bbcb1b17d905d618387b8826b0de41c186668197086410e8270814f01ac03d8952800f001c3ea403b86421aea003c7db000e029c5f7803b042a1fb432a40a78076001c05387db12d229fc5f7821501961952053c7db000e00fc5f88bef007608545a6865501820c0c5f780070076085432a80c5132604f401f8bf1169a029c291804503ae2fb44bc88190a3614640b38b23026a100460d845c826b231c09a40a7800e00ec5af87711c3a38bc30b8f351d56242405f872f17ca2b945f18e770e660bc439d84fb1f8a2fbc10a89930bb6400c01f829d20263e745a6902f17da39f425e8e8b1c8225e44e0882f0b62146c0b581691d6e39cc59e8b230c1e0d747598c1b15fe23dc19a905b03ce1d8c609859b1f0d00ee5a6803b12d222da01dc007007e2fbc14e8b4d0076063c05389730fda2c8c231851b02ed029e003803f17de175c5a68bf102ea00ec5f88c1d000e203c3b88ae517c62fbc0c790030bae3f142e281191d56404c5a681e3067610040b380a68677001c01d880f0ee22b945f18bef031e400c01f85d71f8a171408c8eab20262d345f680a702d605a40b3833b20b6306c591846d0a362ce219dcf351d56387448480bf0e5e2f94407877115ca2f8c7a58bf10cf22fb473e8bef031e176c801803f0bae3f1414e90131f3a40bc0f781dd08c625e42f7851b05c6183c2ae8aff1112155a0bbc1d70389029e73e8bed17e219e47a585db1e6a0a747ce8e1d121202fc5f2872f205e24dc4e08b2303e603ac60d905b06763e1c2cd888880772fbc2eb803b0f5e1f445b7403b800e00fc5f78b4d17e200ec1e583c9136e0c0c01d80070afe416c1e58bef079226dc2af857917e2175c7e282151d560a7481780a71826059c0bb8770888f1b5c4c0430392fe11c4591851b0efd05de35a8400807700ec3ed417592fe0dc4591846d0a361c9c1b1413592da3022091c849115503e6424830281d73ec47d988a3087a10d4101403b97e2001c01f8bef053a2d346128e7d17da001c0ba8bf10cf23d2c70e89091c5e38dc01f8f3517de175c7e282151d560a7405f8be50e5e2d34817817717da2fc45f785d71f8a0854755829d205e15742bd905b18261dc416381350d6a2d3c5418a4908c6048c2368a6312f60b54138816717e22fbc3b882c7026a125c3428bf708c6049c5e989b101f203ac01d417785c6029c0b5816902ee416c2c4859d0b3608b411b84051f0e3a4c73487351cea0bc4745873b1d421d7c75b854d06ba23dc7ab8f6d17c217945f38843066a3acc74e8e871ce22f8c7258ae51c821c943b881bf126a0bd4287417798362b2459182f30a360d941b48447089d029e5f78119169a24dc4e08b230fa203d451f853f053215140bb80a7095217bc13884630d6a12f2609ce7d17da2fc433c8f4b1c5e176c8018f3520263e7470e8909017e2f943978ae50c2e2f8c73b87331d160bc4417873b1d6e1d7c1ae88f71eae3db45f087650bca2f9c42183351d66152c60985b11112209c2abcf8703ce0cea01dc03b04e905d63ed8bf1007e2fbc14e8b4d184a2fb45dd8b4d0f462bcc5808aff174e0bcc4298e7d0ada416c2ab856917e219e47a58e1d121238bc71b85db20063cd45f785d71f8a0854755829d20263e7405f8be50e5e40bc171817502d2079c4448f8706762f8c7258e410e4a06fc49a831882eb04645a6893713822c8c3e880f5147e14fc14c854502ee05d435a8271014e12a20bac9c117da1e8c5f784bd11fe1a9423188bb0bde2f4c0ba84a8984b25fc18d8b230a3607143bf85ef08e2118c5a784bc86330e5c18c4889811e11ec01d8b9a814f029c0ba409b8136106a3c6c85901491b0e3cd8aff0f1a2224361423d847a30f411f4c238a36183a610c94f183f059c40c4c178b6239ca530c5b10c791a5e7d88fb3087e1ec22f2d0132006176c53044198d3e1062283c5e50d2e141a2fdcbef0bae2fd45d785fa981f3cfc7a947b194a61ec2606c68d14a617a25ebc9fd1e7a3ee47a98bcb9f4a2f267b48be71f212de607880f503912c2e4978b7895d7190c40e44bd827a2d3425e4819851e063c4e041178a322ffa049cbf105ea0e5c1c8400797d6001c0498bd717da045a1fbc0a9000a169a08bc97d12f627e405282e08127001c5f58a83012625a4236409390322fbc10a8093031e0a3c5858f3501262fbc0c7828f1d5639f45f68819000e3f145f58a831b2a) (ReplayFast.packedGroup 6 0x29c2020ca830da2215a01dc03b14b6001c5f685bb0c9e130201dcbef000e2d345fa803b00822dcc3ed404180820dc45f889730aad01060208bea80771a1c323803b17de02ec5f680070f46300c5f88f351d56387448480bf0e5e2f947348e750e660bc439d8f4b0cf21d7c5dc8b4d10a639f47458fc520b638bc81789ad058e177c57286171f0e2f8c2a68e71105e3a1c75b835d11ee3d5c7b68be11f2a1aec5f38843066a3acc0b08b3c80832fb45dc87a30d5623fc4298ab70dfa28d45ed85fd0da213d201dc6871e6a3aac70e8909017e1cbc5f286471cd239d439982f10e762fd471780071b561dc44d680410c2e365c5f181351ce226542a58eb71d660d7419a88f71e7a18a47ac8be10e7a1d9434d8007135a3f145f78bf520b604642e284dd000e2a7c147902f17da1aac47f87a31806210c5f38f970e0600fc1d9847b0bbe166c047803b07e603ec37680f108561a22381cf870d751a6e0038a9f17de08545a68bed17721aac47f87a30dfa243c34d818c8deb2fc44b985568d77404c2ed900311651a6e376818b0f8a1ee2344c14f0e891a1e00389ad17d5197e4bd887c8c9f2ee44a18ab685c70c6c17146478a9e001a2f2c6a709e9157e49e892d0de9155e5f889451185153e5f68bb90d5623fc3d188ba85cf0b9c1e643718bae0dc22a2c32310c5113e182844e8a832fc4551886a898f143c212889b0932131a291c6430e9103f64b98beb007e148c07e80ab0fb514fe4b488b6826b16c409a8e4281fb1b14236872701f9026e24b809a89ab25ec16a402589aa135c26184cb004913765f88973154627d437182c0804b11b401284dc888f056c223402f81a200ba143c2b1050d0b4664682d08a7b19dc73f41359c3a04d2268cb99078510d6002875a8787072c0b58aca874b2fbc4c98463018a13f21c3c9b70add0e163fb8276804b146c0124383806e0da21bbca5d20310dc6246831d180d0c565d2888085bb3cd45f88f4b0cf23012160c2c117e10b0e7af8f61139a271a160c2d512822362156c645123109862d2847e84672fbc2f78654841f2cb44b48b22841b3ec47d98435087a2ffa0f1cbf50b5a134209ecbef042a12cc25883c2826b16c442e87111c8103e61568480800f2d340038969116d03d675b835c80c703ac3da88a280c31e4420140258e4e00ea003c7d5004a2fd404f8006804b1f6c003806317de085401289fb007e0a3c0e287ed0902075c07a8135169a15bc08c853d0a82083c4b980ab016603e44b98061041a20dc1d286c481f30d8c542846c813f25cc18a409d80c226ca031c51b000e2d344b98b22800f001c1c18bec80a3392c5f1403b83c60d92003c7db17de08545f88025000e27ec0288215007e0a3c3bf80ab007610041bc80c100fe0fd4333897f00c60d8a01dc0c5007501460288007004a132c5f7821513f62fc401f809d00a2001c01284cb17de08544fd8bf1150611b44bd82d505320de426b8260813b02741bc84d704c1027614c80c10f2a1c9c236897b05a901468018007004a132c73e8bed17de08544fd8fc50b5a2fc429a8e2f0cf214cc1828f4b007e0a3c7558f351f3a387448480bf17ca1cbc5a6902f001a003c00880c516320c84441887509021dc40248653070a0ddc572861718122f8c393847b1cee11b47c387331d1625ec178882f0e763adc3af835d0a9a23dc7ab8f6d17c23e547d4876d03120b5437186a501f239a47388e87013a1b8c23d84770e4e195c28d85ad060a2fbc07b8371013e157c36886570a320c1435288a10d0a03e43a785e900a21ac45e987b1016209d416e8c14813f162420d842500da167416b87490e0604f204ec09d0afe157c028905b17a6228c13a8fbd000a287c4b2877b13fa3ee47d28f9117ce210c19a8eb302c2152a04ecbed0d4a106c036809d013e0b0415d80b3017a072c32f82330d12218423f41619d3a16c441885a6827b1d3c3d886cc80c71c9c2364025804a2fb409e8383000e018c3ed413d97d62a0c012897314da1b5c3d782d480c72fbc2eb83c5042a0a3c5a688ef0ade04f406b80d90f2205845f78215051e23bc09e8535070e018a0b0c53f02ce05845bc869b058614f229fc0d7129e0c8c3d545238a36181225ec39712251246414826087072a1c5fa437988e20de204dc3cb0135018e5f782150b5a0c1414783c50bae0c745b9841b00da15bc03180d9013a0de404f816705821a6a1b8cb23151e25ec05282d4846f166c2a74025804a2fb45558bf481730b1472140258fb62fbc10a800709ae132c5f8828f04c200941e285d7063a21a41e1402597d60094541846d18362fb2012cbed17d62a0c236802520b6001c5f885351f8a2fbc10a84d7099609842698beb11d60c141478eab205e25fc4bd838317e20094003853520b63f145f7821509ae132c13084d3051e3aac81783710076244401b80d104d207142c6823701710e0e231806306f200dc06881c501720e0c73443c3929e15ba1c1c2d502471a1c0914237846e39a21b8c97b12fe2fc41bc829905a900965f78215000e135c265826117e22d34817851b0a32306459187d112fe28fc14c837917da132c2698bf10a6614d41828beb0d0a400c82d8fc517de08547178bf10cf23cd47558e1d121202fc3978be51b2a23ec5728be31cee1ccc178873b1e961d7c475828f1f3a39f4745882f1d6e))) (q (q (ReplayFast.packedGroup 6 0x2b1616e866e8f97273c3e54ab78f421c1a15ec5a105790bde1cb82f695672cbc3c5488393b6220a558c54d0ecd091e1cb839d048d2aae2028276953b2c0c138478b8f162bfc307480b8556202a123c24d048d0bde17a839282cb059417b827489d71ee45688a3d09d52a1e0d485d90a1129ee026838c94e72cbc5654a1793fa2f2c7dc498d97ea274c4c64251942e2fd2126c251049a09d20b9c21902e5269e4d389a313f5299e3558411127a2ee451c42638b3a2b2a12dc25b04c61bf2531c5ab17fd103e207840d0d6d05d657c8afb02e929662d585369493194c02b873e8cb7144c32d4a1991ea136a504c5d501762822508c04d073a263a504c1a90562299a502ce9d06b9094e44c8b3704a5280628d8b2284c3165413049fb95ea328c57849ef9eda1d8a4e6cd9517d636ac5878755139910663698418939b2e7433b8190875b06441d689cc8cd719ac79a49cd8cee2e724e3ca051402207a24dcbef0192126a4dac5d513b62fd24d9cbef044203343ff49af905624a646a80b88cdb24a44ec89dd05a90e0e1908382827b2fbc2eb828f027919364fe864d1f7219b438b45dd8bba09da4b6c03f032e1dfa494c92917d9240654e8bb712020022494c0251635244e4148874920f2fbc14788291519241632889c886a7169c00180a885730ae41a948cd950621aa327caa70c9d22f625b84b51179230e07082a88a7b2f0429e8334917f19440f548bd97de253c22447bf82e217722d7c6e90b5d11465f884510f7e191422b43cd9f720f32143c0bb050d22ce1d987fa91432b7c40e489b941a3d5a444cfbb079913e62f68a10804b13e401246b58d6a07841384437954a2b82107cbad086e083a441cb851291215e376885690fb09cc3c38aca90e72fbc0ce84491866155a435c6d1125121a62ce8b851395215e5518a72908f08542724845815609d2421c927126520de2ce8b8509c50ee63d1885286eb0dd41dc44358f4610d240bc0370bd913961d984e48f6b2a7c32747b3935e09123d8c7f918ea083a269c4d3099616123d5cc7509c5124e18e84928e5700bc19284fc850f0a540c782868c27060c30b43cf9eda1cba1c3cbef079e0f444a78386860f0f143d5420f877613920f1c5990906286a07ec9ad1b2d00965a6820f004a1f5201dc59b011e08fa012cbef042a00ec14a80fd004a2fc43f68306829f37040a78dbe807700ec5a68612807700ec0f18007170a25645f6461392d222da0f1c03b17d6001c07e81e3004a2fc45f68b8517622dfc42f88610be2184c3ed84c116e6155c0c28baa83c7001c323802517e100ee0f184cb0075078e395803b01fa078a3d5c5ad0b091dee32888ff15611dc60c785568cc7063c331472b800e26b45f540fd89ee03f236ac39718111af638b8ac6886b2ee44a28aec861b04e401e804b00e509267d58fbc840b39041028e42832339a473e819081fb03f43ea42478492091c46342018daa1caa08cc1690402270207ec00717de175c21a8bf1153625cc53a8119061a1bb45f58a7f052a2d3407e40b98172390221ac025169a25a445b4357936e118a0cdcbb116fd04d67208ad51c8501965478064804b2fbc003803b033608543ed84350e7200fc14a8135004a0d5c5464025800e00ec21a803f03361f6c39c813517de0a5410a80bb09021f442698111004a1af44bd8a8501e104d65f687a317721f442698b4d153e009447f86ab161a25ec37e888d0f8a1d140c581350c1e2bdc49e825e8edb2fcc23d88448ecb05640af8ab2888f0554223473997de08544fd43a98e720ea2178c2f107511cee39c873a87470bc439d42b985720e8a1bac2b906e91d8e5f087648eb72f847cb472f97c23e5218bc31717c902fe05f8be486bb3ae41ae47119c9a2f8a382cbbb17d904265f982a5021208aa381c31d167d1b5e54f88be8d9329ec5fa445d88ba2fd211bc23717e9102e2058bea8d77276c46f46a7958a2fca34dc17b119919065558bf48c37057452c44d78f662fca091c9dd024513363418bf683c302dc5a74187830e078221ac007033610d45f587db000e00ec265819b17de135c30d831d051e085443b856f129e0364266461b935a001a266c4591431066e5fa8bad0c3500be0cd802e886b001c5f58bef0bae26b21abcbef0bae26b2194cbed10b21aa447984cc81a737046df84350295025619480d2810302540404191920a1902069c19101a50d561aa83568d13271c2af46879d3a2f022afc4110f72157c13b45fb82d608ea2eec17910e50cd62ee8334807700ec3ea45bb965a24bc56544fb953e29c21dfcbed0f42211c382403b807616ec27d868717da2fbc0648bf5031e17ec49f83be8d0f001c27d8beb17da2a7c54186d1136a29da27dc5bb17de00ec0c785d709f62fac2dd8bef0bae00ec0c78007169a2fb41478b730aae085432b856f0da62a7c327c6ab177221e43a2818b0f72243c57a879b127a17f2314c6d70db609ca2ddc00717da18a42dd8c1b10fa1b9c2604647953627ba314cbf517da2fbc01d818f000e07bc3148295101e118c3768a9f11fe1aac408873e8c53001c4d68bea8aaf2fbc14782150505137635086c8860f1f6c2b742c78b6218da0b0ca8508f617a209aca9f14d625ec54f8a7115020b5457d8af90f721a9c0c584f5120e0c1a08cca9b12e615aa01dcb4d0a7e00ea078ca9f111a) (ReplayFast.packedGroup 6 0x25a45f2447597ea0ecc23a44db965a29ea210c8ff09b501ae035807b084130067208e4310762104600487d969a2bca38fc71f10f92f465c28bd098cb0ecc3e14c6397e60ecc2cd83ea98c300f40394c5f891a2cd2611c785183d22762cd881918a20fc22a1c81916690ede21f84390d2e1e1401e89c1038a05ac611430797ea0c1c2a185ad17e6161454183b714e11a0e341889c8f1b27743c64c5d83022a0c4be82cb14e10f8e5a683e298b71ee44fd4c59969625cc591475792d222da137c26f0eae05d262bc45f05d60c625dfc9db177d125624a8bfe989f036c1384bbf950629c24d0c5ad13410fa61f48bf48a872fd42d68542916722cc5fa47ad85f61eb2592c9dd0149096657e8aff04b126fe32289be94f700fc28d8a7a815f02b405781c8961f2c3c5fa46cb979a252c569851b0f1108be5f882fd1649062e35588f5031506960d286ca831722e454f822f031529ee5df8c4e9437168450d48c197e20fd429a8a7b11812066011801f02d21e1440c44dd8d1a137262acbf300ea023403880b498a3146c59787b690e70e5c4394c4f8a3600fc1b24c4d97e6023c2cd86f0959f2b4c64e8ace989729bc6688a6c988f23e43df4c43933e191a620cb4d17b12cd65f8831d166930fe5f9845f07d530f603d83e69483279c27d44dd8e9a290426e4c3b85f62f9a61cc9731835229e25588a695930bcc1828ac8982b2fcc0458c14976f2edc0e24c378a2607cc0e3487385d60daa383c03717b61a4c0e2454797de175443943e98b5a151a0d0c1a1065a218a0f8c70703e219a2072c2170fe9038607280e107d11fae5dc8bec87ff1a8c5208a38859f2fc437f87eb059e0ffa01ac0c5006a068a61ac97b164522e63558a9f11ea1ba43a24153842a22e20a8c15302a21a2c52c4177831e05da619cbed0e0a1e8c45d48a78a26229a618c2770f7224f457b48a7863e229a617c08f17c1224e2d683b3112526fe4df8456968b144c01f80e69183230413a4b4397de26dc32a496b88ce25aa2c1c2170b052c3e5d68a3b19661a524e9cbef052220a42404747961e1a8411887468b07160c34a423b811e08ec5a1859b0bed22be37688af090120865d888208f572fd43d5858a9043274c410455b8e0a16b45a2855a984f1c142d68aec94cb0a3c5324a638b4a298a33fc67f0d320d82112c24b044a1bf2366c6cd05da0d925edc03701552c0e4158bec91931b4454f84f487b7123c40d4317862e390405f89091c3a312c72141e5919207921ecc3db07b114f629e83348083273c020454b984e2fba1d3c3a70a95068e00881a2958f0e9c5ed4a118fa62fba1c3cc6f070d066e4f3819a85ef0bdc5f84a01958e2fc2130c26117e9196e18f865a91fb144c50042a394222fc20f1c2a303c510de47e84368f631ec45fa4847908e2fd2272c4e517e90c1e1838bf4917b31dc45e48578192215a2a1cbf50a861612455c3cb0442030403f489d93e622aa129c89d04a50ce619c8b02840327541004c2d811a0faa51dca3b17e930ae00e8019041130a6011801f0411307601f877e97832fcc17584291521028e2ce8b87178a24c2014c0df0052028a02ac39300aa1ada316cbf5175e18b215ec7b904ee24f40f4429385260af2572c2c915211bc63788bf28fcb2b945fa444f97e2113c18283928fc72e345c98c008ddf1f8c3f286ee966b0fd42fd418b831609da2fdcbf1072230741c943d985da0f642fd8aca9247248c4bf865a924725cc5f844e7a04a416427348cf82fa05e45a68b3483cb233c0f28bc08de30ba41f445c78b8e1bc2222cbf30b3e11144914c2790521972612c51312ed306e3748c199546060260ac42d07d92de65f8853500ae2de45924c138a2605da344c68917e1234e5fa89e711a528a65148270980f25fc18f886b17e130161fa8247011a08f25fbcb4b12e62b9a359c59d0b361aca5f3cbf1093217ac60e839097cb2cb43024be3896a12dc2c1823295870a442cd821515852f8610a859b12292496492893291572184455441f85e6251420f445397ea212c5d7845297bf2d645764bdb8a9609124fecfbb13f92f3e175836e890b12144724b3784e2021c1f5495f811a2cdc11e46358baa2f3a1f8c72717e6117c1f583f10c6a257a5e7cbef0fa92f2e21482f5112922c614e8ac28fbf22c43ee87df09151c56139848b0e292f063db82749777276c356407180e22cda5dbc7930ed92a761998a9c95bb122c56e4bab83ba076c35b4b7d82ce091c1204b7998c20e2a23acbf50b5a1e442c440fb97d6022c23a814301f51ffe5f785ef0ffe08841ab4b5b95062a1459f4b4f80f201a42104a1d947e2df22decbef052a16f24aec27108e2068e0d18a1c87d72fcc4ae83ea966f2fcc03d895d166d20be7388bed1d1a20ba48bc969122d0d5e5f7829506ad2cfe5f58295179d2cf600f80190132117c210443596b210d259ccbf1153625cc4a286f2966f01ec03883ea89f71b4427d43098ca6194418449c991fe1b4432889c8963312342d9c30500d9152e47d87291c6e01442a5453d8b6614f2587caa70d4228e257ac4ab116d1c7e5f989dd0e3d161e5fa848b0b0d247e5fa885b123d2b9642d869495bf0edc1d7846c8c032fd44f3860095ab2fd45d68b5a8b63108424c86f2866b23ec3948e3700a2185c2d8854b1cd239f419a4ad18a2622a2563c4970611)) (q (ReplayFast.packedGroup 6 0x6e0b681710585006600c801b0c111e761e7866b0e5d08665f9821907fa1e721e3cbf31f1215441e34cc98766117c4a94773943e416c3b94cc79852034a662c2ed0cf521460c98c888e8b21443a24cc38596237a64ece371939330619d875a997f2e1c0cd4cbb9136328a397cf3d0e5d0b1e60b82c68e5f2e3c3974783864e119c3c14cb9880e14225bccbf1060a125c5bc4cb79d561f5265acbeb0efe1e541384cb393b62dfa249c3bb08ce124a651c679079d31b67348c9e8b4716a42d18bfe976719d47ce8fa49217023c4854b3996962ce2225c97f0e4e112c536404d83ee013403945938b4a164c2c44b8b81da39a44174b499e7a2e2a20ec41d18da108a004cb4917660022560cbef0bae328a38ac65711ea09ea270cbf1128205640ae815f16b213845f7848b0e2a2fb45d787a312922b0457b44e189c232d44938cb2996b321c5f94cb397e205640ae815f0e2913865f8894116b22fb45d784e0972f2ebc5cb4cb193be276c2c24b77876a2dda657c5d314d5312647a8b0695c32d245704081819a084c04044df97de120462484de995b064c28987b69913144c64445b38b5a16ca161c2c30cf22fc263dc62b18f63872655c1270d6d31e67178c788e5f0f3c3978ca98b823d4a512ca250ec9284e7c38a131f11329e01a827086d3231c1b44ca597e20e64244839291a32fbc47788d104fd1c465f982cb0bd118ae31580510e222c5430b4ca397de0354158827a99432e741048a608dd72ebc3754c9f858e32141224a3b9b56327a253c4a71475327e3aa8620993b20f40284c9b907a298204dc5ad060a026a24ec3b30b5a032c24e4a49953e292264bcbf50b5a08da356c2cb0d59092e114824b16e9321673e8a6091e72fb447986688307060c0288711162a184a63cc90d1c6e1c4463d8e1d0c2531c647d8c170d3a3872398c73118f12f7e42e8ab50e6603b464b489d876622720cfc90d033d1cbe7b7872e8eb73dbc3ad47639ede1d8a506cf6d0eb51cf6506873c971f28347ac48f791ee1cf25c5c8f71eb10d7674f835c848b3a7c1224317862e39d25b2c3171ced002e18b800a817f02fc73a4ab5817e39da42ec0bf001518de42e86368c7b217431e48fb90ba39ca315c8fb0c551ca647d87288307060c31549e382be056c16a49d1971e2fca29ecc8517e905460af8c70828305040a843a7874e14f24b3cbdf17e510a6368842892b7276c5c5493f956a2fba457c95b17dd0cb62ec893e835f085c4574035864200d2068cb6517e900c6068832d035e00c2052c9e3014917e62fc8bea88ff11fc5fa429788f20a5a00ec2f500390cf635288590679210e4e888428b5f0b2c2d7492592ce27944924c9992d22a24245846c8d8b2fc45a986c498f31ccc63c4c9781ea0bc263ccc7905e124360c18728916f2fcc23d82eb121907f60fe87d481db2fb473e867701d904b6096808b020d07f645b8909017e3aac0fe83a2916f38743e047ad817e002c73b87328e6b11b4393879483ff0ec43d641fd9cfa2fb400587350e6619dc7348e7481d703ac0fe81ff04190b4616882ce89432fbc14784a08f3f2d2c45b43138f3e0c4a64ac08f0b363202649cbc501461bc41384c81843224c2458c8b1053a05a413a812f190132460478930991f2fcc1d78bc0828b051409685e497f32fd41fe87fa84df09bc2824bdf97322fe2422c2eb0a262112379cb990e5906960d286f293af275c55fcabf17e92e5e3d18bde893b166c24e4533939e2e5a24ec6350956164219bc49d0a660cda5b1c2151919068e0d18bf28f3b2fcc0d180ca8de32d8c378446597da23fc3ce8464920b1b8c3528904991b2fbc3ea4c8b953e10825b3cbf50b3611d22e3ca8508d9029643080a48b432ee45b344698b420a7c23485c699130c9c2e9850891b72fac047847b0522236a643c4ab0baa268610a89a091432b5c4504ab58bb22ad2642cbb10dd7130434a45f98dd617e261dcc3b17e1226644c8bec93430ecc4d0447d88fa119c5e14c839e962fc433c875e98c310fc21c860296c3231c4c7433387ea31820e0c97316c106ce0d981c0834711ec62640338bde09c419980330345156e3dc855a990300e4083415382a62fba03ec82900f9256e0c7828490db2fbc2ec886c91cf04b44ad442991fe239a003c42901d2001c5f9497192e2041a63fc8ff0fc1239e3288aa30fc11506473854098fb1f545f74c7b9c5e1a745b54c79905e03d263ac5d314e111fe2c58c7708fd30b60ac815505c1301e1938c068b6f2a242db40af82d202bc120402b8056011c0e24b8f88be30b413a461d8c3a18f21dbcfb11f6610fc451894700060eda201c01700222fd4258840289df25fc28d84ef0c092d764a18b8e852f0a5c2e2851916b91e9e5f983c10f4d05ce25981728ebb048c5418a1c8e7b1cf43ae85c11ead15262d6854898e731bc3ea4c7197e22a8c4a0896f0de5302e13884011815185e47d861693f70bcc4fd4c6f842a2fba4e1c9cf138531ae07180e908492dae71b80508cf72fcc164867a8e6f2fd41dd8736932f023c11f803b16d51f0e19689968d83021436045758e0a15d43e14c5f97e200840118c5e98af277c1e2846c803b008c00e8c56898f131c5f6493f833a035449f8bec97a311ec5e84c6982b20b525f4ca8317d103b67458ea080ab01540764c6797ea16b41d9858894f7) (ReplayFast.packedGroup 6 0x13417182ed17321e1c5658b0c808b2fb4019895b008901366538bee808b1f543e08bef008a063c026803501b603844c9817502c610020bac7d50f822fbc0c780e1132619e47558a871c3a203c6d5818317be2ad407680f51e6a23dc7a58b7b13de00cc5cc81630b0a16b48098bef052a0a04060818f1326176c1b88fc50cb640bc33c9003007e08cc3b6847105f60b8c7c382ed079e2f1c0f981d503ae0edc35b86190ee5058e00b818f0922073c60f40e18faa08545f740db8faa2fbc14a804d06e200cc55180db042a2fba06dc2810dda0602026c0330faa2fbc5f88aa3009a03243768180809b1f545f7818f094101163ea8033008a276c0a98b30808b01140198a7f18ae1f545f7803500661f0414a818f007e036c5cc892f165a2b2c268816b0f120d7c17183a50bde13f402640db8faa2fbc01a87c1007e00cc14a818f04fa0b8c176835f17322cb43c4816b159501360e784a8808b00cc53f8bf1154601144ef83c514e901165f887d517de2a8c02287d511662fba022c03314fe2fb440780450b3a0134376885713b226fc3dd892f165a1a3c38f89670c9608c448c404d8faa2fbc0c784a0808b2fc43ea8bef031e2a8c0198a7f052a2fb440789cb0e12085c3828b4b120626fc16882cf0d3e1a3c445865711e2295c1df849b14ea1bb4165864b1232115c1188759130a26f45c88b7480671f545f787c1052a063c5f983b302ea25fc0b180330b9e17142ae896912e62fc401f847b176e21cc60a851b0a2e1e140e5816b0142011413485ef01b6038433d8ce3009901165f9847b07662fbc14682c904c618944ae403382c62fcc1d987d517de05d43e08295031e2fb44b9897d00662fc45b185730aca0a5c0228537176e2b7428d8517198a29a2019c1630faa2fbc0ba818f12e62fc415484b5096e00cc11942a98faa2fbc0c783510941058e5f983b30faa2fbc0ba897f0f820a540c7856312d225cc5f8803f08f607fc43982a9170e15845db8c150a361e1422881cb078617bc0b182ed01c20132154cbf30faa2fbc0ba856312e62fc40ff8593055217bc14d8a3f0b362fcc1d9858917da1a9447f8c3285531f545f787c117e605d44bf896908f600fc4b98bf110e617142e78295031e0a342de88c712ee302428b82ed0592202c24482a90286230c3c2859d178d158e5f987d502ea2fb44b9897d17e21db414d8add19cd05d60ba8b8717da2c744f889f305a9107e1768bc682eb33945f987d517de1f041d9818f052a05d42ea855d176e146c302417599ca1f545f78175018a03042f6835082eb1f545f983b317de1f040c7829517da240c23d803f052e203c14685bd0caa295c1598217043e08842b185710dfe2edc28d851708a20b2433d8b950c4a0bb419f827d12ba2b3c4c48bf102ea194c4488b4b0e822ce420f48c38faa2fbc3e08bf30766063c14a8bb70a2e11ec14b828d0592023c1f6435197e6166c3ea8bef17e60ecc3e0818f052a0a5c5db851719d231cc4c980450b16298c24482b317e611ec164867b07da0d444614ce997e60ecc3ea8bef0f82063c14a8bb70a3607045f8441f85ae107a673c7d517de22cc5f94ce597e6166c3ea8bef19ca17545f987c1031e0ecc14a8bb70a361812672c7d517de22cc5f9437592ea40bc1ba4ce3815a0b4a019c221043e00ca653c5ef04f91db65f7818f194e07fc01a80c104f911465f983b317de063c14a8bb70a2e00fc14b828d0b7a0acc33d82c905da1db41e142d1937e0b44228426397e611ec164808507de0fb41768262960f2a7c5834a67953e273c533444197721102168c2d117d914de29c85369207240c5528ae099c3276423645978b8a165c2c54537856614da142c0bb05092a1e486880f1b551d1634f8744922f40bc31f4033896a00ca45dcbed0dda223452b87a111750dce79a872f06e5147e36889168887147c5434441928a2a6c1ff4319863211042218bfe86e703cc1b94cdf907a2daa66eccd505710dce7c8876b1f4a062466c837280373e9400d8bc880a320f402843738eea287c1b947738ece208c0c4877286eb335c81383750c7e335252ed00719b517867a48bf10ebe19ac47b42d98bc23eec16c43ab9f720eaa4b2ca5d20351dde4b2877699b7259480d4cd99f563efa3b5cfa90ed521767d48fbe8e672174399400b80161cca3bed0590ef927ae82c89ea99af416c3be4553a0b6154a66ad05b13d532fe0488360913b2cbc44e4ca788e2329a649c59d170a324a20fc953083d2d765ae82728923003c2484545801a1512375c6eb17e9129e2538bf498ab019c0378c54937f26fc5f84c69909632fa2c9c3b30b25242e4858bf282a305740a8414782aa31a20a0c147028116c62d88bf099771f545f746378faa2fba288c19f0c6d11a6288846883ff0c6c0ff4035801a00d247dccbb0f39067e31588fa80ff01fc1384051833e01425a0cb2716822c8a669c54d0ed12ce659c8bf0979f0e5c5e747e98dd223d43f44ca783fe329a4d3c9a719a32c0400e4ccf8bae1d6a390cf9d0e41206e24c848d03011d6e246831d10351c86390875b1f5132a65a683b88eb72834654875a82df12cc0b74c5f852a24da3cecf4917e2226c3ce404d87ea013413a45b185ea317a20fcbf1083e16c2665ce8711f6331c60b4bc7978e0f0a5fec66b17f92ede5f9803f176d0b0e74a88991d25))))) (q (q (q (ReplayFast.packedGroup 6 0x36443142d1951e1a52167c01d13a10b0e54f851e80333e9400c8bc885530b641de8f870aa20eaa146c28f115d0a063b88bee84ff0ecc4e8427d817e1cca134c15702aa1b6c3384263842a1ec2130ceab173908de35084f4846b064416e4231907e2baa092c2090249089e42f84648447035424941259b2a2fac6d5812483f7365451d8bea83bf39a421f843903be32820f9ce6901be39c47178e1d0c2e03ca0efc2c31526079a0e8c6e104ed009e0138beb03a22a0c5f8897316aa21ac3ec82ca83a32fb45f581d70faa07445fa8b730fb5075e5f88b59139219440a886a505a9047e642835c806300c408f41d1804e2fac35d8bf0839f136416a411f9c5e047a013c0270fa9072e2e98a9b0dba072c54d8a0310b226ac4f287d283971c7435787cf133e32bc63a896f0e1e266a06dd02701b5068650288d5034107161d785d90f050686502835d105602e453041258eaa0caa08fc9cd12522e72087ce691c5e1a1c49483a680632c0c5ce4029a0122592013cbf317e22fac5f7803117ea043c5a98973004e2fc4087902f17de00c45fa821517e6166c7c48d950e5239a405f80df1d561cc441780f50bc215347a48e711c5e2fac0148bf1021e25cc5f7803117ea08545f9859b17d6325c1d986270b5a12c43c887ab0b2e1cdc3e082790b9e181414789b7006e1f4428d8bd3038a310c44989d11256133c2874029a026176c3e08e1d051e185c2a883b30052175c53d8a5b1f8a3cd43ed87d117a631545bd8c430c123e741e787671046287c1ef877519ae0ae466a863f204e400c4ba402997de189c5fa8551051e176c809902f042a3aac5f888b3151a00a45f680f3086a1e747ce90030ee63f1406a83da804f1944551812517e225cc362854115461b443288bef17ea08545f9859b023e0ecc3d587c10ad611f43ed860504ca0a3c16a8bc117a6146c14c81df13a211d432b8607004e1202092c151024a15ac16a81df11fe2fb2092c12517d9047e4b98b5317ea085457a8c96821f2fbc0188bf517e62fc45f585d5021e2d640d08031023d0686328815117da049655186d10ca22d645fa87a3085223fc3fb8847184e156c382893b03a2184208fc54717e9043e5f9803117de321c5fa403197da2fac0188bf113921a943288b5902a20b5205ac5291e6900c601889f113e60b52018cbeb00622fbc5f8809f0bb225cc55189aa80632fcc5f88beb03962fbc04f819d051e2a345f687c1039e2fbc147819d151a084410b85130602241c16d81a100622f6c488827f021e047c092845f0446089c38580b50aea0be20e7cb97127225044f982d483972fb45d8877b13ce03ec29d8bef0a8e0cb434a41759e922fc45fe832a82c7176c3bb415397de0a3c1ac414f8f462d6432888ff093d03ee4f3864681e739f47438bed08b626bc64f40df8e5231ea06ed027200e405406dc77709cd017e02f8c0881172fcc045842d07dd00ce5f6803317ea2e1c22940a789de0d8a050cbf513ce2c3a022c9eb057100ce022803317da048c26a40458faa1f045f7818f008a00cc5438e1d101e36ac0c18ab5052a3aac5f68bdf01da048c07a8b9901b63f140a78035014217542e785c50ad215742bd8579205e03ec0ba81f303f61b0c06980dd1906037c06086ed0f22060440d9013014e1ecc0cf8d9715060b544ec8a6c814f3d2c07581f903ea3e742ed86792006226c4f7876703121dd466b82b919aa18fc8138975143e208c6518a0d1f0e03cc23d879317962c2c3c28b01014e2d3c24240df8faa1f045f7818f0142175414a817503b216f206ec1230f5e0b52050c0a10faa2fbc0c78c6f03b2264a026c4b5096e0132050c0330faa1f045f7818f17da01140a7803512b62e6401f8295038a072c5e385190a2e02841768401009a19b406f80dd02a61f543e0803f17de063c14a81c50a36304c0e04153994a1f545f7818f18de264c22e880a829f1f543e0803301b62fbc0c78bf11546060414a86ed0b7a07645cc8bed024600fc5e3892705a903864e7844081b71f540a940458faa2fbc06d897f008a25a44b98bf100662e6401a85c50b9e314c0c78bed0246256c51f829b0f0e10045868acb05da0b8c2f7828d04c200fc46383691812145c58f40db808a036c0708f3503fa1f0401f85db0066400c3ea8bef0bae3f142ea902f0b8a173c6298a871c3a203c6d58183156a0a540c78eab17da03b44ad80f511ee053c5428ccd1506365c07d8f9d02c61f545f785d5052a063c0e087ed18be08d435f416397e23d2c33c8b7b13de05d40f981fb01d61b0c3b380d30312067c3d98f3d01e61c8450f877719ae0ae466a863f204e336c80389ff1f4a3e4411b8f86829f1f540198bef008a175c5f6812308da276416a40fb97da2ee40b140e19e6a07f43e0803f0bb61f545f785d500662e6480185d71f8a40bc2e285cf150e38744078dab03062ad414a818f1d561c142b685ad0b4a404c07680f511ee03846668a7915062a046cb80fb0bae17545f689030f5e1fc43f689f516de209452b8187156d03ee5f88f4b0cf22dec4f781631f3a05d40fc8aef029e067c3d983731f0e283c07d86cb19a21e120bac03f038a146c302416397da2a7c355884311760602070cbed024611b44ec82d481b71f545f780450baa2d343ab40458faa2fbc5f68033031e01140918973147e2fc414d80350802) (q (ReplayFast.packedGroup 6 0x3963618bec814309b45f682db17de31a435580a117d61b445a686f501ca23fc619828b0f6a1164667426d97da11443e0861520062fbc20c85d71f8a0b6c2a88f9d1b2a1ca46d58beb0eaa014455a873317da19dc7558e1d033e03d41d486c504da3d2c64182b917de10642eb860a85733e2455881890572116c73e8464857319e45f587551b5636543948051156a38740cf80f50bb6400c2eb8fc50aa23e7447d849b143e1ddc2df82b919aa182452e89ff1f4a2f240808a7b1e691b2e00e82748c172fb45f58a5b0c1509b65f78bed0832175c5f586d112e62a8c13681c1094a0e2c0c784268d8b2fac0eb46158d862fb2293c8ff174e24144a082d488331b2c3628bed169a1e8c20c8bed11fe1e8c5f589030da21d3c3fb8a970d9a1c1443e8af915f6235c2938505104a1852366c2db108e2fba20cc41905b6211c5f744198e0a1062365c2db0d8a2fbc2d6884684db2fac3688aa3055a25cc5a589030f462724214865111fe1a943dc8919103a19543a983e313722e9413688d70a4e2202362cbed0d87296c24f43a78eee29741d34375a0260dd209ec13d1341141e3ba8a1f0a0d1ae60c488230d5f287c347469192ea058a347d0030bb61ddc283c975074f16fc3048cd50571058e80185db074d00a601490030bb6058c283467b94b62fac3e88c428ce327c44f982d48b7325cc3d7864e808b400c2ed877714ba01122dbc969151216e42db82d48a0f18243038506846f1d3411b45bd86ee1de42de82b913d6176c304459388562d1c2c94125887e10e4092866e899b057c0ae84cc8cab250416a464f97d6111c16a464b9802293c09a40458b7a182402244cd8be21bda16dcbf305b62fb409189d905a90b6e5f68beb17e62a0c5f584cd17e61a4416d82d486eb400c2ed83748c7f277416a460b8fa21d722f5cbeb12fe0c744c34521859623321cdcbf10a420e6c1c945a58cae1fda259c9a5064a12cc38144598bae116406c80d70f2216121d3c835204a1de4305864a840333045e4863f074e08022aacfa51f122f22293cb950a4d015629a830517d60a8c02a855509320e5c5df89d08a0f169481285070571155629a830517d60a8c2f5855508be2efc0298b368c97141c2d282b88c731b4405286388a4717f429182768c8f203413b8797110918ee31d8bf280cb1b4454180650f9518fe2a88cd286eb1dd41ba463d981a2fca31dc92d149a19f2319c0f51d561f5230ec0b904122f2c43c4553940a26bc08f44798da22d243978cc11f1204045418bc31e9508060c48a1f08f101065f7820100821f72079ce6901e511e64ba87770aa6182466e41cb8baa072c5f7417982f205fc533429f88f20a7c50d4491802e065c24846198e52337c06f461198f2243464e460ba052245a2a9d0270aa5182681389168c0f401c38d45e19e7e2e3a283d02f0a0d16fe8178cd68b7b40bc3be45a5a05e18ea2cbc9ef0ed5164e3b1876a8a9b15343b5458993de1d9a2c3c7630ecd15ee4f7876888571d8c3b4419f833e265219dcc1713290bfe19d8f9282eb0bfc0ba40f3885603ca09cc13917dd1216215848489fb238427e404d98ee01320a0c5cf028103e607c8bee899f175426742238bae088a2bcc7d5165115d63f48bee8a8b326c30e400f801e1512216c59317e910ae0288c70884f22745f9406380c6145c106438b8bae0602101cbef11be27744ec82e082830ad40a04139805e26dc483407397e200bc19288930136258424b8305136e09c42168427085605bc1fa82750406012c01e8073071604e43454081851e02045d489b08ae32d44480452795162cac35c428b8fa226ec145436386c613bc604428b953e1b4436f87d881f30a2c07c43fb848e30140b4824085b72fcc5cc852683372fcc4e78a83170a292c0cd806510be26ac4658273144a2552117c28f139e2a0c5f8817309420a341fd8a6d05b625fc11743f992f62fcc2b18629144e0fe22b4c4c11041158e4be8bf3150628fc342871083a307445f944cf8956133a2b0c9db170a25622adc19d191114de06a86d312e62fa2294ce411c860814305451f97ea2e045cf85f68a33323c4e8431985d60c62287ca33099d10863248420895b0c745f785d90a2611d425688a889fb1b3436c44e78a362e8a028c05101bd13465f782e317de063c14788d115b2076461044cf863e2b42054ce1d092600c45ce8cad0151131e2ff87c7098d132636888ff15462d5448286330fb102d647d80b50e5d02565f98bef051e063c158809511de119c26b8828816b02d47a544b197720d7a254c79b17722bfc5a5886e81330ecc5218b3d0132108c1798ba689431b4c36e85be893f1f4456e449b9f3a154441140318062124e6ca8beb1b561d5431e4485907a31b21e3cf9d078d09a6134853c88eb2fbc2ec815288cb067c743445797ea212c5c387d10b0d114e4b484c915be2252228cbf5170e114a220c7b913222bc43828a36886f0acc52c441992ae26421e1c6d30e290b9e7ce855105cd0efe4b1879e877b29ec2ea87d517dd0e9e2a8824886e72d2c327437196ae10da087c6871606043a1b4c89910650d7e57f89c486bb21e44c843599c3a067c73480f286a32a7c3fe432b946a28c4538428985122fba180cbef031e0a04250865708310ab63a782ac851b0a345f74227844e2fb217cc3450f4d0b8e0c7831d00a6) (ReplayFast.packedGroup 6 0x2fcc5c2806482df2fac5f6877b17e1058e3e081e702c62fac3aa8dab0136365470e837b04363e24110867905b63d2c0b782210436079c0b182fe82df05bc1ac8eab0fa905be5fa8beb0da23f142a88f9d1b2a1ca404d8e69017e36ac3aa8051105e09f42db8f350e7604043af8bc915623e944ff83bf11f6126c0b743bf813636543948e69017e36ac5f5875500a220bc31942ff875e119c5fa8bed169a14fc52d867112361bac2ce8c3509ce146216dc163013e2fd2110c16317ea027c5f8421b82c62c6c5f641e782c62fb458d8bf282c71f043ea82db03ce0ccc7a58beb1b2a38741bd809b0aa219e47ce87291cd202fc6d5875500a220bc13e8eab01ea0bc41ac8c831136162410d8f8911f6126c17f81e71b2a1ca404d8e69017e36ac5f5875500a220bc75580f505b60ccc7a58e1d06f60d6410d8f8911f6126c13e82f1190615447ce8679113616241ed81e71b2a1ca404d8e69017e36ac5f5875500a220bc75580f505b60ccc7a58e1d06f60d6410d8f8911f6126c2cd8bef042a0ecc4af827d05e2320c2a88f9d0cf2226c2c484670a3208846158bc920063e94173839512ea058c1d5866f091a38745f587551b562fb404d8d9514f62b2416e8543077d0f6e7e28a1f07be0f3217fc2ff1f8a287c1ef868e879b154433c8f9d14f63cd40808bc91f4a27fc1bb8162877f38bc0c8435d97da2fac5a687a311fe1fdc1ae421b85b6079c1998f4b17d6365470e837b013636ac3aa8eab06b21ca473480bf00a220bc07a889b04fa0bc46418679077e2fac5f786d10b362fb44ed8b85014a225c54789870bae119c04d828f14f6181416a851b00022e8c25e870304ea023410d43bf85fe3f1405083a3820229ec79a42ff9b2a1ca404d8e69017e36ac5f5875500a220bc75580f504fa0bc464185511f3a19e47a58e1d06f60d6444d858917de0a5c10a83b30bae088422e90031cfa330424d83950d1e0b9c17f8eab17da026c7348a7b03de00c416e43338766166c5f58333185a1f74661832286670ecc2cd831506472fac368847d03820efc28d8bc11746274218acbef17d62fb43688aa312e61aec1c588470a4d079e3e081e685b32fac3688bed15460ab418a41e783ce1f520f7cbef042a063c1408289056607bc0f68b6083cf3e746ca8729013639a405f8dab17d61d54028882f1d5603d413e82f105b62fcc7c382d90646320c7a58e1d06f60d6447d854d0cf20ccc7ce8d950e52026c73480bf1b562fac3aa8051105e3aac07a827d05e20b6c5f98f8705b20c8c6418f4b1c3a0dec1ac88fb0a9a19e41108bc91f4a33647558a7b03ce0f7c34743339f8a29ec7a58f9d1e6a04045e48fa519b2287c1ef868e83cf3e1c5f98f9d17d61d546d5809b1b2a0f34444843f0872079c33782091c5e08d2191cbeb0f5e237c31f41e7891a2fb47d88fb3087e079c52988c1166a05c41798b4d18b50b665f982db17da2fac5d789db170a02945bf8a8f05b22b9c32c89270eca2b5c4a542d997da2fcc4ed8b8512922fbc5f586d1175e2dfc54789870bae029409284d100020b52110ceab013636ac6ca8beb0eaa069c1ac810114f63cd2092cf9d1b2a1ca404d8e69017e36ac5f5875500a220bc5f68bf313b62e144a48eab01ea09f417886bb19063e1c7a581a706b223ec2a68e1d0da22a0c5d78b7f151e29dc54b885f1206029433c8e2f14b629ec16a860512aa3cd44908b2b164e192c080899917923e9473e8cd9024a0b64801822085b71f0416d4315965e2fac3688a830f5e12bc32c87b90d0a1bbc30742db8136009c5f88beb0da225cc0e08ae30a361f6c3db826d04062fcc15cc59b08fa09ee5e089d084db2fc43ed8beb04da237c3d789dd05a909b65f586d117e225cc571809b0382009c5f984270b3611f428c84a481cb3e742a880e50cf21622110c3950d21087e80183a6834f36545f581a706f5077e6ca862b034f1f0470e416f943e069c2de41259f3a0f34092888882833e744ff89fd03be2b1204dc09b0fa903365f78221019a09ea090ca830655043650f83a68137026c5f68beb13761f4426a80ff9772296c16a860516ba250c55e83e28143400c2a88f9d0b120282072cf4917e2161c2c4866b020102860c48cc10141026e3e0809a8143126c357409b97da114416d80a11d562fbc072826d1f120504086814104da2fb42288beb0da20b6c0508bef15461fc40e087db013603fc2138a6e821b2fc47a58073202638741118fc50cf2400c6ca87290c562ad439985511f3a2f9479a83a30ebe2ac40c4868f143e126c1e78b7b171603d2039c5ad00e503fe5f782b10bae03541ed8ac11366087c191409b96562a8c5a584510766240c5f586d10f4623fc2148651103a03fc3ed83b30b5a0ae424b802f0e56026c19283050e0209c420d82c502de043409083330a9103fe07f822314de29f44768751107211043a540ff91fe2fac16080ff10921a9459d83150e950ae64818541058203fc57488490d4a2cea0a0cbed08a22fbc16d80a112e62fc41118fc5200615447ce826d1f123d2c33c8d950e5238743158ab50e663aac4b48f3507461d7c558818901ca23fc26a86a5186601cc809868f143e126c1e78b7b171603d2039cbf1052e0ecc395814100e509b65f6845101420b6c5f7826d17e2088c305426d97da2fac54184510da202845e187db16e5))) (q (q (ReplayFast.packedGroup 6 0x320c1db806c84af2fac5f98a83189625f44ce8bed17720cac1fc815b169a2f72110cbed17d62ebc4ed8b8516fe2a3c4c3406da006404c7ce8f8714b629ec0368f3516f60f3c2a686b881d716e45f9400782c62fac5f989ad1b2a1ca404d8e69017e3874315882f1d5603d4398803d0082058c10d8c831e96125c7ce8b4d17de2fb45f98b1b0cf22fac5418f870eae296c79a8b7b079e153411085c50b9e03ac1108f9d1b2a1ca404d8e69017e3874315882f1d5603d4398803d0082058c10d8c831f0e19e47a58b4d0eae3cd45bd83cf0a9a125c7e28bed17e62c6c2ed8c611046287c1ef82570b5a125c4ed857f0b66258422780070c05095e80183a713fe3e945e481f3020103ae0369013008219e47c38d950e52026c73480bf1c3a18ac41780f5169a1d5c79a8b7b079e3e747e287db04ae208c21f88a301d6018c1fa830c84af287c1ef868e848b2c34236406d8f462d345f98b1b175e276c5c2857f0ada2b245798b7f084a01b44a385770981088601e8bef17da2fcc58d82150af1086e2dc8bf282c72fb45f98b1b007a2dcc3ed413d97da2fcc58d8b730fb501065f58bf31506026c5f68b1b17e2009c5a589730f5e04f462c88870dba0dfc1708c2d16821f74595868513ba2164223848f0e220d8453b866305ae2a8454a804104ae1414528870b13f6108a09ec09b004e2fcc5f887af12e62fb458d8bef0cc6193a086cc85048901065f788e9118a1b9201ecbed007a01045fa860110c2217c54780fe80831f5409e8041021a00f40b1901301362fac5f98bef153e1b445f68bb911fe322c3df82370f720f8c1798297051e08542cd85ad09ca319c2e784cb07f60cc209ec13d007a2a7c5f58bed1482279c4d5897b044104f60208bf3007a1f5409e4041807a04345f58bed135a010410d80650bae079a032cb8500c9086e01e8beb0ef62fb2086cbf105b600f63e0803d021a19e404d8bed16362fcc2a88f8917ea36545f587551b5639a470e837b1f3a1ca405f8051105e09f429d8a7b05fe0efc52d8f4b1e6a3f141d488f716f62ac41e7849b143e0f7c02289ff1f4a2f2408083591d56247c3ee848a8403296c5a68c350fa218b2086cbf5013e2fc2023cbf10fa217c4160403d866604340b19013007a011c100853504360a8c4518d950e52026c73480bf1b562fac3aa8051105e09f470e851106f620f408f83a919063d2c33c8fc51f3a0a3c80182c3042a16b42cd8c67199212fc03386ca85873e1c558818905861f52199c7d517dd0b0e04d8dab1b2a2fac3aa8e1d06f63aac1ac8e690a221ca405f8051105e20f408f8fc50bb63e1c47d8823143e0e9c4ff8fa507462f2210dcbeb02c6404c01e804704021b445518973066606045f9410d859e1f5404d81632026011c01e82012006086c7a5867917d61b447e285ad1b2a38741bd8f9d0e5239a405f8dab0eaa014441785db04fa3aac07a82f106b21cf444d810d0b36154463383b3108e03941de84cb03123cd422784790202126424d8a1f13c6087c62e82c2821b3654394809b1cd202fc6d58beb0eaa01444178eab01ea00f40b19013008e080410d8f4b1c3a0dec1ac889b04fa0bc439e9003169a38bc33c8fc51f3a176c7c38ca30b2e1d5c1d1818917923e9466c826d02190b3e3ea8bee858715544ff426d9f3a27fc4fe843f087219bc104823484372fac4b9833316aa1f642908bf284032fac368809b17e2009c5a589730402026c01385ad031e01545f5821517e21b44551897309ca06045f9420197de080c5e1888711fa2fcc39387db0f6e06562cd827a80ab2fc44b98aa30136009c5f586d107162f0c21381c0808f2fac01e86d102c6404c2d68bed175e011c10d816f17e6166c1d98325032a05cc29a805505460b3a0cac03d008e058c8098beb01362fb45d7816f17e60ecc2a8859b1f12086c7a586790da216d47e285ad1b2a1d546d58e691c3a0dec7ce8729017e0144417827d1c5e23fc53d83bf07c23cd41d488f716f62ac41e78c551046287c3ea83df1d560d640808bc91f4a27fc01483c705ba18740c8416f8c722e144ed885f16fd011e5f586d101362fc401387df0d762f0c0e08bef032a109a01ec163202600f40b78305091a0f140b190130b5a106c16b8bed17d6272422784cb071e175c023416f878a026c5f58bf1004e2d2c4b98b230fb63144136820302de2fca023cbef0fa900f601e85d70c6d00f60b19013078a16b41008b1907ea223c246830517d61b445f685b50a7618dc33883e1089e0e4425984cb000e2fcc41b8275004a00f402387db083d086e5f586bb06662fca100c3c501362fac5f8802703821aec0ca8bf318a205be2cd84670a31058e3e0816f17ea2fb40b1860110c2217c54780fe82df1f540b18beb043626b47c48fc502de026c6ca8e1d06f61ca473480bf1b561d54028882f0bb609f475580f505e20d6439e82c31e6a2d24100816317d6086c3688bed14822aa44bd822084030b6c5f88f4b0cf20404801820085b72fac3bd8bec84432a7c35584f3065e0b5210dc7d502c605bc09ecbef0bae2fb45dc8beb0da22a7c3ed813d06b905be5f98bed02de2c6a0f3c215091a0f14110416f83ce2fcc0b78beb135a2fb41e2848d0436273c02089390bae088654f8beb0da22fb45dc8c8b06ba194c18284d30d6d086e5f98beb139e237a0f3cbeb17da) (ReplayFast.packedGroup 6 0xb5201ec02917da1dec5f540298faa3e7404a855101ca3e240328bf10cf23d2c6ca8beb0eaa36ac0288729013639a405f8eab0e621d7c558882f01ea00f45f7818f051e0a5c02583b3000e0c8418d80cb0b36257c18e8fc500521b444bf85db034e015c24288fb0936287c1ef821f13fe3e945e481011e6a0d0c1a6834b06921e9c0e6847081cb01945f88007063a0262032c7d5012a019401e83b30b362fbc025818f17d61b440e0847d18a209ea032c00712fe2fac5418065062900f604a855100523e746ca8729013639a405f8beb0eaa36ac028882f000e176c71780270f821f540fd8679063a3aac1ac8fc50e6203d439e803d1e96226c072809914f63e2479a88fb0202126c5e48a1f1f4a0f7c4ff821e807b026c013800717da2fac01e89c906fa0e044a082d7174e2da204ac09517e2001c18e8bf301332fac541800712fe3384327409597e61ebc01e40658fba30b42d7403d97da2fac42689c880531f5404d800717d61b4404f8bf10bd62fcc2cd897f15c60c8418d80cb12be0c745f782970052012c0c780570f8200f2014cf9d000e2fac368809f17e217ac5f985511f1219e47a58d950eaa36ac0288729013639a405f8eab0e621d7c558882f01ea166c4bf8ae306420c6c065895f063a3f140d38e2f0f8229ec0798a5b1c3a3cd408088fb0fa22f2424d848b05ce3e9422583df04da2f040148209046a0f1a01ec03d183e11c202bcbf30b3607e40fb81f50f0a0fc45e08a6f08e6298c5e5403d97e6166c0438c3f0f6e0cfc17c400797da00f45fa80070c022a3c430885f01fd001e31b8057000e1f0440c4057813600f45f68b1b17e615447ce8d950e5239a405f8bf503be20bc7c48007152630a413e8e2f004e1f0429d8a7b0cf238747a58f350c2e1cec73e82c70ebe2984801811f15621a1c47d810109362f241ca82e71f4a01141d5866f0ce20b7448f8260807b00f43ea404b97de1f0440c403d81362fbc10a803d0b36001c3e0828f17a61f6a01ec7d5000e2fbc01e87c1103100f65f7803d00962fcc10a8beb135a175c2bc404b800e2fcc01e8bef042a0a3c02b8f87009600f409e404b9f8a086c025405781361f043ed81370af1012e7ce8eab1b2a1ca404d8e69017e037c398882f01ea30a471787c11c3a185c036873d1e9623ec2a680270cf2176c53d8f3502022f247d28cd9143e0f7c7559003074e39f40a0403d8faa00f40038bef0f82206201ec7d51f0e001c5f980570cf22fbc01e8f4b013638bc6ca8dab18522fac3aa87c11c3a0cd47558191181e2f2473481fb0e5202fc028882f058e047c13e83a90e7a178447d8593169a1b442ed875705ba1c5c66c804b0bae3f144d68221143e09b41ef9003074d012e0038bef007a2fb45f9805717d6012c4d6806503cd012e7c38bf300ae19e45f7803d1e96026c7178d951b5630a45f587550f82387419a8eab0322303c5e48e6903f61ca405f8051105e0b1c08f88fb169a1d5c16e871719b209f41d4873d0bc2164c1538f9d0cde22241ef809517da23fc3e08beb0da22fcc541822113b62b245c281250096404a04acf9d0cf22fbc01e8f4b013638bc6ca8c2917d61d543e08e1d066a3aac0c88c0f17920b7438b8f351526176c7349003074e39f4154405781362fac5f8802704060b6440c404b878a12342d6888f083618f431d82d70a4500f65a58bed029e1e8c47f86510fb620741478118800f1f043ea805717da00f404a8bef042a015c04c8006807b2fd4300886110be2a3c07f4007800e026c2cd8bed17722fc41d9895f07ea00f4179830517a900f601e8bf1092e2fb43d1800705de0e4402589d1003a2c04261887c813302545f8803d17de001c1118057135a2faa02bc0950136001c01e8bed01322de402b808197ea2ebc3d18a5b040221f455d891a80af2fc424b805701262fbc1588627005e166c10a829705020ecc2e78c050bf60bec1388081184502665a680070aa23e7404a8bf10cf23654394809b1cd202fc70e862b105e3aac07a873119063d2c3ab8f3516f6162404c8f89079e126c0868007012a2fc433c8d950e52026c73480bf1c3a18ac4178eab01ea3d2c5a687571e6a2dec04c8f89079e126c3988c831f3a15442c4803d17de088c03981f31f8a404c50f83df0799043617f8fc52006287c0c4804503e62f5a04ccd950e52026c73480bf1c3a18ac4178eab01ea02547a58b7b17da1e8c01e8bf1092e19e43988c8317de001c58d8099044601cc1fa8fc5202607cc08080a1175e2b2443e83911602012c3654095807a08bc0868bef000e00f412b818f03820154628845f012a058c04f8bf484af001c29d8bf50766026c013859b021a0c8a117cbed128a2ee41f181c10cf6296c55d87db0fa22dcc2534163892e063c0e08c5112e60a3c5f68beb0b360ecc25084270a9227444d38a6e80ab058c5f7818f0382314422f8095056201541404163813e2fd2086c03d01d62fbc003803d17da2c6c11185b881d7026c5f68b1b17de009c33185b8800f1f04003406d858e0432020cbeb185a1f7435640078faa00f45f58bf317da2c6c5f78215051e058c003828d0942010429b822f04ad01065f9816317d600f404d8bef051e2fb458d8007031e0ac414080411f8a36543948e69017e3874315882f1d5603d43988679150601b401e85b916f101b624b80eb1e96)) (q (ReplayFast.packedGroup 6 0xc228405197e6000c58d8bec80632fbc147819d151900763e0800700ae2fc4018852f063e0a8c043851317da2fac368800317ea16d42fa845f175e2c6c028885b11ea1acc63283eb13a20fc4032808d000a0e5c17a801d09d22f9c32987e10e8629bc26385ff0e9e13143cd8b131321014673e808700ae3d2c0018bf100622fb458d8f891b2a38745f587551b561144734851106f61ca40288ab5033e20f408f8eab06b223ec24d80951f8a287c7ce85510f5a0ea46418ab120060e542ed867900a600c4043800300ae2fd45f68b1b012a2fac3aa84511b2a36ac70e837b1d560d647a581011e6a0202029cbc91f4a27fc0298a5d2026036c1828607078e2fb400184511cd238742498beb0da2001c02b8bf1006214bc18f82a317ea23fc04082dd173a02a41fb839717ce1fda04ac00700ae2fc4297831f0546144c5f78a9908be064c24685b108d20ebc23382e30bb209d426b88290eb6152c2228c2105120acc46381d50a19021e0018bf316362fb2018c0991f8a02542a88f9d010e3e2402b8bf10cf22fac0018bf501023cd47a58bed175e187c70e8d950eaa36ac73485111cfa124c087810117923e944ff872900a22ad40cf837b03422dec1e7849b0f5a1cec3af8ab1143e0f7c2ed900314ba036c30383c705ba00c475587d4813339f404a846717da000c5fa8baf000e015c5f88637010e17643ea8c8f0eb63aac06c80d70a1e404c654872506a6025402b8f4b010e3e245f587551b5636543948051156a38740cf80f51c5e2b1c47d849b1f3a15443d683a919062ac45f8867917da0eb46078bc905ce0f7c7d2800317ea2ebc30f8e6902ea19bc1d58052812b2fcc043c00316362fb2040c7d90fa2326202bc05717de000c5fa8bed123e27cc4f88a1080cb001c2898cad17e6119c35987d70bea146202bc065000e015c0e2800317ea2fac36881cf13e227d2032c00317e619045f6405796b2000c5fa8beb17da2ebc3d188ff0da22a8c482825915ee250416a405597ea1ebc516405386ee400c2ed80dc8007000c00385d517de1f52025c0070326196c40b8c3680070f8400180070a8e1f52001c0030f8100ae5f983b30b36001c5f8831f0a5e0a8c13f8c3f072e0bd41758087131e014c514400397da000c0258055000e13c4280802b096e1f545f880070326144c32e81d903da071c4c7803706aa10041b6845d03dd0156015800709562fac3688aa312e62d2c02a870509ca2fcc54187af00ae1e341704057917a29ba015c5650ae6160400384b70a2632b45f586d10b6a17d40158bf100ae001c44188bd0129015e5f9827f07e230fc22f839705ea16c4175808708a6015a015c9730055012e0018bed00962fac4e5859b17e62a0c003865b17e22d2c55186d1060e01543828cb113c10156156830b115a23d4180404b800e196c5f889230057001c2898cad17d61b4435d8ae30b6a2fcc2fa82b880071f043ea806517da001c5f9859b053e2fbc643828f000622f40ce851307661e8c5f581d70a0213c402a8beb03ae001c2898bf30766166c3d18baf009621f44af80af09922c041fa801d005501562c587050b562e9c293887d1602015400e80af07f600ae4c7802b04fd000e003819d17e60ecc2c88a2b0b561c14003851317e60ecc47f87a317d61b440eb887d0a4e012c18f8b0112be02bc1fd801d04ea000c01587b9090e126443c40658f8202041e28064812b2fac5d7816e81031f540038bed010222f4032cbeb0da20192040c09910d2001c28988ff0f46067414780950ff60fa42c2870501360c7c5a685090cda0bb4040869f04961bf2040c8ff0102264204dc1d717d502665f787d4812b001c0ce851317d62a0c47f87a3175e276c6038b4d0a12075c336852505da0254346822514450256147819d11fe2644040c2311622207c0e44065800e2fac4f187d9162e260202bc38309f1015657f826717d6240c36888ff12ae17f43dc8643114206c441c87f30bf1012e5f5849f0d06056416a404582460b52005c00b008318645b2403d8c222d92014c007064e142c221400797da001c4bf802917ea00f4300886110be03fa01ec7d517da00a4020803d008a00a404f8bf4808b2de40404041808200a45fa8045013e3d2a022c09b17da00a458d8bf31b2a1ca473480bf03be20bc75580f517d6001c18e8f891b5600f40d38755090a02d424d85511f3a1cc439e8ab11f8a287c1ef8679008a27fc7d28bc9020229ec79a404180522fd404f8bf0807b026c5f6802916362fcc2a88f9d1b2a1ca473480bf17ea077c4178f89000e009c3e087d50a7629ec33c831d1d563d2c79a8fc50e6203d43af8b7b1562400c1e781890936287c02289ff1f4a2f240f98100805300a43ea8bee80530104014809b007a189c10a83b30b36001c147829700aa0c8418d8471136e059c02587c100ad015604d828f0082085401e859b00522fc4013818f17ee2f4c3ea805480af2abc5e989c100ae030c19f83450a2e2b92025c5cf0095015e0e1805b06820d1c5564041805200f4003804104462fac541897f169a2c8c32789d904890106014809b17e2009c331804101d500f601e87d517dd00f6014803d000e2fcc3318beb051e1284541897f14da2764327404b920e1f5201ec09b004e001c18e809917e500a6003803d17e20c740148a9f17d625fc4d589e913ca) (ReplayFast.packedGroup 6 0x175c10a8029000e1fe425a84b70e05029606d85d7042a001c0d48beb0da2024400180d50f922cbc3c580a501b217b441b84eb08160a84057400f827212d425b85ed129e003c09e859b08ce1cdc2098460827b001c0d48beb0bae1b4455980a482732fac0018bf1128a273c5418a9f0ff2161441b8b4b01b61c140d284150f721e6457b4137800e06a400785ed10a102be0578282814b000c4e78beb1506128c2058bed02f20742048c029000e085419385d717e60eec2cd84670e6e28bc06c84610826000a014c135000600a404889ed108624cc5f982ed08ce1e9a048cbed0052035c14c8003175a001c0d482150bae1aac38a8091098209cc3d086688123175c06a802901ae085400381a90e2a06140018beb153e2152014c0070bae02445f8802904f217b432d402997d62fb40148bf3014a04d400188430d562eb400382150bae130413987a10cd2195c029409180522fcc4ed80d500062fb43558bad000e06a410a8beb0bae25145538a390122104443283c3055902462548002805303540018bed0d562eb42eb8007035208545f583bb0b36119c09c809101aa001c5f6800317d600a46438c0310260dca014c5d7000e14bc14981a9042a0c9c0018ccf0faa036414485ed134a00a409b409197e213844a28aa7055a1f644f38a39190e10bc258841101221894139829b0ace253c38a825882731b445f54137882e329453140d581aa001c2a380d5026a000c09b884306521f4a09bc0d5000e07145f940d581aa08542eb818c806f094c121400f81b2174c147800f006e29940ea825c826b001c58b40db82da036a076c5131839012e3ea8bef00160a440478be1175e012c0058291011e2f845d782170d2a27c44f982d4809724542ce86230fb1007e42d8baf0046007c003808f0d66012c3f289f113e60b82025c00700460a7448a8b62804703b4059401f90b6008c00f8baf0096023c42d8baf0d6604d2025cbeb0006064c3598ad50c6a012c3de881880971ef40258513043a07941ad4135853a05a411c824f0c6104ce005808f05220f64087c51b165a2cbc01f810e824b3cd433c81fd0ebd048e05d88e680b3236c02c8829157209d203fc82900fd047e2f7810682331f545f74111948a291c09a40e5853a00fc2898c1d015603940e3410f86ce0fd40b480ab0366090a085c6350e250416060847081db002c3ea8bee81b72fcc00189cf17d62a0c0bd817d03a102d604a80648123000c4f38bad17e62fac19786a9012228e421783ec8167153c00140af8cae2c1c5f6409580062fac3678c4680cb0af4001404591f617041e74041801632ea00cc49b02023e7400c400b8faa010400587db0e7101065f687d908ad002e00586c317d9006e2008c0b0bce163c4758b3e8033006c0b88018807b199c176822a8017002c3ea4033933e2a7c36884fb0dbe1c342f2400b97da002c1458045200602cc2ed8033169a002c02080650cf238bc3e08e1d1b56184c01e8c7911fe1f4433b847b1d563f143ab8a5b0eba3cd40fe809b1e963e242a88bf507663e7473e80ed01ea23dc558818916f60f3c24d8a1f043e02545e4810108b630446158c290329026e36881330e1a2f0a032c6d111fe2fc42a08973120a04cc16a870d04ca21aa020c7db17ea011414a80bb08f600fc2318111011e041a005c7d1008a2fd447f810502161bb45a687a300161aac54f8147160e2ee44cf86df109219fc04d8c30801700cc0598bf5008a1f04082810b01e619e406286ed01823aac6cb8e1d16ce38bc02080df0c2e36ac06d80f500160bc453d8f3511ee19dc0578f4b16f602d422d8e7d00c902be3d18b4d11fe19444828133015e195440e81b718b503ce47f8bf1120a03ca085c5df008902d65a68fc520261d5c79a80b4820b00fc14a80bb020a118c3ed4085810a0b7c0858106821b264c0cb87fe81ff25a45c44045808a2fb207ec9730119011601980b317e6048c26a88ff0fa22e643e0803f052a2d343d18903008a296c59189d90e32249c3ed8a1d164e2cac49b8921178e29e40b58231104a1a6c5e6876f04ee2b6c137883b0d3e2cec43386fa81e72fc4551804681873f146698249018503ae7ce8f871f8a23ec080854d0032030e0c4850680333e747c38bf31046217400c869681672fd405984b5096e1754281821510e902ce07580c301661f02075cbf301d62fb4289803f11c605ac5cc80450e5a2c42075cbf317da1e3c59786f300890396203869281872fd40ce85d516be030a059c31f0a26067401f897917ea0a5c14a847b0baa142428e81ff085a14ac1d280b3118e0b245ff836f091223940a1805d1089006e7c3872f02023e1c5f9882310ba006c2e540dd969a1d5a06dc33b033e30a441380d28197195c24040c397e22d4c5f688ff0ca2054448282d480cb01944138c10816b040405040af954622fa054cbed1916089c446409b82fe05ec0b888ff0c8d026607e8616812b3e742a881b4811b1bb460c408784922ecc66c40578c42015a032cdab0306332a02bcdab14c2331c2a240538faa1972028c8cf0bb9007632b87b480071f540298bed17de0a3c00e805717e200bc0018bf500a2189c003831f1592021c2e885c909ee13fc17781ff048e20a40328270810f000c5fa800700ae2fc400e805117de189c0188139127200044f982d480cb059c557405397da)))) (q (q (q (ReplayFast.packedGroup 6 0x2c25a84b70ab208cc2be89f9010609e4517403d8d3a0674147803f001601fc4188c2b013a11dc2418095013a1a74289819d01da0c7c040870500fe08147218e4104160084162803d0b3a2e145fa82150baa163425a82330fa900f61cb8483150a0674289803f069e0c7c01e8bf5042a17542dd8667126a0bb4071822b139e277c22e8147084902561048725054a022404a8bf5042a17542678b4d00a6010c2ce807500ce15f45f6824d1772316c29482f3027e107201ec9db0d4e00f204ec69d0a260674076831f010200fc1a7870500fe390c720809d00422d1416280e50d3a06740768705063e0274289803f072e0dbc17282150baa1f5411940e597ea2e144ed87810d4d027634e819d051e03b401f800b00fe08243928089012a2fd42ea8043042a16742c5806f020e2ccc2f74095970a010a040c03f0e0a01fc14788271062023c23d8bcf04120a94521809d012a0204521847b011e0f5c17489530bde01a4083408181ca0ecc04040e587e6166c0b8409d948611ec047800b06de262c1eb83e50bde041c03b80690d6226344a9408182da2fd203fcbf3107a01fc00380030166009c074807f00062fcc4138831175a2fb43d1817b107a20c441380b3004e027410b8bed10b602040018bad000e067418f851317d60a3c7218e411076210461482a50d4608241fa80e5065a279c546813d0bee147c2e485d1097a30945c18473037a10ec2948aaf12d6095415b81ae82f709dc3dc893d169a2bda074cbf5042a175402980e917722fb2074c007063e2fd45a684cf052e000c1028e431c82082c413883118520194152820907ea03a43d18bec81d32bb448782f3128a2c0418c813f0a560e4a072cbed0d4605f441385fd119102060018bad000e06745f5828f0baa133c2a3855701b20204032409d8fea000a040c65706a101fe5f980e517ea01fc10b8bed175e1acc0478081185630a461f407f81ca2fd434e8bf30102023c1478831185230ac22f80e908f60fbc3b082ed013a008415287250f722e845e6851b18be135c400819700fd05d65f687a311fe1a7c37e40e997e603a42ce8c2b1852117c0058081011e0a3c41881750d3a0a3c0ce80e9045a25420bacaaf02d611ec1f782ed159a1ee41528b7081d32fcc6158c290102023c61f406b98d601ac10440e581022fcc005828f042a11ec074408181022fca051c21502ea2fd2040c47b0d3a275c1d98bf512720ec4047828f02f6002c4eb83b317ea24e407287d90102028c48d8bec81030ebc1d98bf5011e2ddc04088a482f7037401f817f02f62fd20bfc5ef16ee041c0c0803f00163904053832102fd060604f8bf081cb0674076803f0a262fd4047828f13ae0ed45bb817501ca033c3e1417f8412033c03b8365037e2aba067c3d5019e24c408fc06f023d029e43982eb072e029a0bdc0a314be2fb2074cbf30b36023c48583ed01d201d4104409d97e611ec53d820917e630a4720803f05d62a4404e836282eb085c0b68694822b2fcc2cf823f022a0fb20b9c0e9121505c65fa8baf17d905be551888d030105b65d78bec82c7279c5fa4151818202ba0a7c2910509051e244849480ff17bc5bb807e827b2fd45f58003124a279c1344139953e190c355874a826f226c7a5843517d902a60018bad17d61b4454f823700ca190c054413586a20e12079c00d002a244a070c6ed0dd215ba06dc7ed0319036637686e90add035e1188c12819313845f880c917e219144a28aa316b2236418986c7111a25bc0dc85e481932eb44a289e7154619440f483130f7222343a340af842a02bc2ea80c917d903560598026819303cc2bc406182e6018205ac00b138e2b0a057c0af008f2fc40078973154606043718bf11546011a046c00f12e602342ef8a83094902be3ea800700162fcc057851b165e00fc23d8c95016a03142f783fd189902d65f9829708f6002c1488c2f011e085401d859b020e01bc06383b30de20fac4858b43136e045407780e90b9e071c5ff820704e902be5f889730c09029642d8b7e80af36ac02b40958abe0e7c344400f801e032410a85d70319024601f8795136d016e00785d7042a03240c640518fc62a5c3a24043947a101428a834e80530da45f6400f8bae03545f580070006003c0148bf30166009c0218215041e014c2678b4d0cae2f6403280950f7e1b4c22440438e9a1a8446440298166003c01382150006001c5f580d50bae010c5d6805b0da6024402984cf0cae00a4028409181aa2fac001874d0d42232202dc00317d6035402d874d0d42232202dc00300862eb4059800f004e001c06a85d7099e2d342248bd90169010e3e085d7000e0854059800f004e014c32b84cf01aa000c0148beb014a1f5436988bd0f7e1fe42ad841100860bb4048868d09ba02bc06a80030bae001c10a80b300a6195c5f586d30f7e1f541478513033a0f4c1c3867d02ce167402d824104a62fb2057c83716e9029600384490fa9024600187eb00c900a62678c40801f02445f88029042a000c2eb80a5000e06a45f585d7042a1b440488bf10052003c1e880d7026a000c06a813909562fb45538bb90e2a0d7c070817910f502965f9820f04c62ce440a83108123000c54f8beb0bae1b440078015002604d44e1870317e5003e1e280030122001c0d485d7042a00a41938135001e001c2978137014a) (ReplayFast.packedGroup 6 0x19a200dc471015d00265f983fd0345001603f800517d6000c4c6800f1359001603f800516362fb2002c07f000a0a6400489d905a900267218e41000a22ac16281e1001e2fb40608299007e01fc00488ff0da221fc40340098f2a2a14236897b05a900163e8803d1e962fc4014800f008625a40928f3512fa25fc8018679007e3f1410a8b15001639a418b8831104e01fc2e5828f1c86390441d8841147e0b2c002800f12fa01fc1658a3f12f625a44bf803d17e20854005828f040a209c418800915061a143148a710932006c19280db0822158a00dc01b001e25f400584110066158c01780de80370c142d6806b0ac6173400d8477090603dc010859d0b2a09ac34582f70e4900864db897d00fe0b2c51f897f007e00f45f8821500160a3c7218e4100ce24c416289890d6a194c4c18094803701fc01e8bf102222a0c7218e41107621040718aa50fc500264be807f059628fc4b4897f007e00f45f88c29185601440048021150a2ed4044803d17e20bf400b8011007e0854005807f051e08147218e41041630a46158bb5135201bc034814300f216642d18bbd028a006a010c03d17e2003c03f82cb14e2126454f80da8013002c004808f08f6325404e40098faa3e1c34e89b700a2002c7348b15062e365c30c882f1c3a185c007802912fa01fc1658a3f007a3d2c5f88969024a3cd44bf81ab0cf23f1410a8831104e172c1478c291856390c75580f516f60f3c2bd818901a600244db8bf1042a30a461580bb005e2c841ab879104e20fd4093812902ca0e42004cdab06b204045e48807001203142f7879102ce21dc3d28bed07ee23fc3528037062e186441780f516f60f3c1248a1f17da39f44308057074e2e74326400992fa01fc1658a3f007e0854005828f040a390c720820b16860d5c2e78657012a02e455c8b090b2a2c7a002d013000a2d34007897d00fe0b2c51f897b12d225fc01f803d17e20854005828f1c822a0c342862914e212640748009192a2b0c43981bf0e4a008404088ce804301ac5f6870507710026007897d00fe0b2c51f868512f618a45418a7101d225a44bf803d17e2390c720883b1082158c0718111154a1f8a002cd970c3220bc07e8f8701d600841cb82c516061a0409e8b7b079e15ec0c480e5000a3f142e58b85197a2e4c5c6868f143e208c7ce85c3087610cc004880481cb039408f8a8514f22a040738c090a360bb456988050a0a2b845f640eb801639a458a83171b2e1864417869d1c3a185c01e8f4b17e2049479a90030356003c10a802900fe0a3c4188c290412052c3928089125a2bf40848a0716b602ec65b86ed14e236ac07a8359153e1364075413d940a03d44048eab067a39fa08fc97d059603944bd888d14e103964bf849914aa0392084c07700de090c2ce8bcc81fb00fc047847b007621cc4d48077041103a624c807f150625fc01e8e431c8220ec420847b02c204440728aa50fc5039634e85e304d60bb4392802505ed038e2f1826b05da1b54392406b985230ac047847b0b3600ec1d9806b1735037e64a827081b7005c008837908020b942d98208813b229413840378a5a32fc01b40958d321a040f5874914aa1f9a028c97b1119010e0148605007e00f47a58bf1042a002c1478b2d1e6a010c596883d0d3a146c01f803d17e2003c58a800b1cd20c5c03f87db0efe1f5452d8eab0fa203d4165882f00a2037c16a84471b2d010e5bd8043011e11ec64a859b09b6029c174811f0411010e3ed8b2d1e6a00f47a58f8717e219e40218bc90202003c41e807f00161a7428d803f0efe2cb43ea8a5b1d561f44165805105aa111c6cb81f280a311c401f884f0e4a171c0734043801e3f14801803d17e219e47a58029165a0494418882700fe172c7c383cf0af60624595869d0a3600fc1248a1f00a21f6c0078fc5200600f45f886791e9600a459681251062209c03f85cb1f0e0f3c2bd81890d3a146c01f834f0efe11c402182ed125a199c1cb8724808727747e28831104e172c1248a1f1656010a028c7db069e1dfc16a89d9124e010e80181ab1f8a20c441385cb1c86390441d8841185220140218b85171a0e9c4ff8fa51f3a10ec53a80090865010e0848aaa807b003c03f8973007a056c0ae816e807b003c03f869d005208544b982d513b2000401e803f01fa1f6c06d86050e32146c02387cd13461c942b58a75150a039c1908cb4807b00a44b98b2d0c0900a603f802917e200f405785d5033a004c079800f12e6306a01ecbed163601fa014c07f005208545fa89db014500a6014807f012a003c2ea869d051e0674070831f007a209c418803f008609dc39282f5072e1c8c4a6802505da0bac115403d812a175434e828f033a20c47218e41108220ec03f803d114e02740708b4d01da014c32b8869096a08cc5f68b8d17261e8c1b88051132102762ea833903c217b4434409580fe00f4128802980fe26d401e89db139e33344ee89d913ae0fa40718bed0f4603945fa8bed0f46014c32b803d00fe08147218e41041620c46158021000a0b140f8809d0b32272c04a802902e90276029865717ea07c411282f517da16ac22e800b051e051c53184310742107416b86fd04a608a401d8095106e18341768513007e0c7c04e40e58e4a2bf443e40e397ea06741c784b5096e08cc3e9409d963e0dba04acbf5033a)) (q (ReplayFast.packedGroup 6 0xfd402e806917d900365f78bf3000e11ec01f801510e600343ed80410056012c019829d011e2fb404e80491922059c3598937008e1812034cbf3011e027452f89970b3a30f202ecabf0115012613885ef04f2012408380b904ea16740374015801a1f6c003829d12fe11c40b389370c0900360038bf308f600fc0538bf3076a001c019804b007e2fcc23d87d517de0104047829d002a030408387db002600344e9812b017a1b0408a806904ea01740a48071038e1f02038c517022d012e02582130faa2fba025c2170056012c108847117da027434a802b00962fb404e82110fb6001c5f982170066023c55f86b30de230fc41485ef0091012e5f787d4806700ac5f9804a805701045f9859b000e0a7404780b1122a001c0208bf30b360a74047847b007e00ec0388007008200245f9859b0fb6023c23d80a5006604bc1d9802a80e30214038807b07ce033c50a408597e60ecc0038bf30b36023c23d802b04ea2fc40208bf30fb6001c004859b011e11ec1f6829d022a1f5404240b1842a2fbc3ea40a58082001c64a829d014a1f545f785ef0bbe120432b809a814b1f5402d40858082001c14e803b192a023c23d803f17de21d400e85ef0b9e041c077805d018e2ffc28b81c717462cbc4bf86048097012c5f6405f87ba017a033c29d02ce0662029c31b00a20c8423d808f0b360a7464a823d08e20ff402980a500ce12e425d82bf0faa2fbc06680c9016204ec0428c450575020e5bd873d0202020a019c03f053a2fcc004808f08f632544b84017802228842268a0b0bed00460198beb150614ca004c011002e002206dc15902aa0b5206cc5cf0a7210da011c02317d5004e00980f317dd0356148800b185d0166005805881a301040a040b781a208ec5fa4085816e0212069c8ff027103360868bee81970a4409140c992262fba04fc09d013d006e00d8bf88187006c5b3404f842a013a05cc09d0c4502ce0a78bee8097001c0258bf48153006c45940a58782006c3d440a180162b0a02dc05b17dd002e00580b280830104059402580360092030c01b00c1027e1688bf4813b2ebc5fa409580360dd2048c01b0185022600d83a68107006c050408180361a3a03fc0fb17e901f600d847e80f32f445fa40758036100a035cb8517e9019e00d87aa80cb006c1f44057813e2fd202acbc517e9014e00d8b04809f006c3644047951e2fd2021c01b139500f646e8bf4807313045fa403793e22fd2018c30f17e900b64f98bf48053006c271402597ea003c3ea8bee803f001c59187db126d00762e281e280372fb400e8007003605ac00f8bf3170a276c014802517de181462f87da80470a4404180c10d7d006e00e801f17e6276c5f6802917de003c5c280250046001c302851b165e00fc02384db12da0bb4018802d020a1e5400d402d803a007c5f989db17da00a45f78b85004a1814003803f165e146c5d78cb310be218400780230b7600b400082d480632fcc54189870df2178a016c00712da0a442f78639012224743838cb48047007c5f98b8500462fb4012cbaf151e32ca011c01d003e2fcc003846f150a276c236401f803e2e144ed8051003a001c047859b1902008c5f7800f158605ac23d808d17e22fb45d78cb310be2a3c01284db05d217bc31c85de804b22d44fb818714d9008e00f89db00522fb200fc01d003e027c5f8401f98fa007c5b6801d000e0144561816b076611ec48582ed14e6166c10a8291011e2f8401583eb0de232044af803f0bde09d40998107067e01744bc87da803f0074003847b00a200740038c7d0522023c5f0859b042a0ecc1f6802b00ea09d464080390de217bc083802d003e003403e82d70599007e23889b7131100763ea8bef003a000c01287c0803b2fbc01e8bf3190e007c064801d00462fbc01e8bf30b36003c54f89e717da1aac0d482150c6a14bc2ab8153051e195c15986ed149227d4535897f053e0fec4c7402b82e60fb200fc031003a2fb431a8547003e008c2a3803700622fb40f08a9d192a220c5f9401f97d6000c019865b0ac212dc0cd80fb003e00aa01bc031003a18d425a865a806300c45f7805317e6010c5f6885b003a064c0f0804f08f600dc138857501d9010e00180330085014e4ed803117de00a45f64031803a28241588055015e189c5f9401d82322fb431a8215033a0a3c00e87c1004900765f5800301aa1f5406c84cf00a600c45a6801c80ab2fc4007863517d603545dd80af03520332028c0410165010e5f880fb17d500f600786e70cbe15a45f640258faa18d410a810b033a2f8c289803f018a03040768cb9069e17bc1e480091926276c01282ed15962c4201bc3c9189900be37686e90da2236c5f740278faa2fbc013819d127e003c5fa893913e227cc16a4027800600cc01388d317d9009e001803317ea279c5f68a9f005e2fac059802710da1b440018bed0d562fbc2ec828f00662fd44f38bad064e14bc32d8b1b0b0617dc5f98475095a19742ce846908aa195c1598a4906e60fec1c6402f97e225143ec85a100aa2fcc23383af085e2a443f7853c804f000c0198bf513ce02cc013802f0066000c4698bec805f2fbc5a6860112720cb42568bd9005d00ce0078636805f000c5f7800f17ea2eb42ec819d051e2fac05486d1153e000411b88d10b4a0192014cb85175e0292010c8f30196) (ReplayFast.packedGroup 6 0x27e432986fd124e103c0c5825f00fa096c2ce8acc803f00ac0098021153e273c3748bed1892108400f402b804a004c01589ad17d500ae5f7829100420014014831f00262a7c5f687a30d5623fc0158bb90dfa00cc0028bef0baa0854376815280672c1c3e287b910f900ae00285d5042a0084009806500ea10341e58309035a03846454029800a004c5f8802917e2009461c402997de08542ea80af07962fb403284348047086400c40218042085400285d50af100865f787d4803f2fb43fa8bb913f2250c0f483ff0f71007600982170fe900665f9808f07660062008c01300222fcc2cd8beb000a2fb43fa843503960ecc10b84ab0051006e3a780d2803300140098bf318c6166c204807c802b2a7c11b40138faa2fbc00285d5042a000c0ce84490aae004c0a880c50cae013405480430b3a00543e087d517de00142ea819d00061124062840102ce0a444a8401580ca013c3828bed0f460c7c289803f0cb62d3400a8bf313b2277416a4015802a2fb43d18175044a08a427e401593221f0406b400f825232aa002cbed001a001400787d900d600f452f400f801a00140ab815f06050016167800f000a2d343ab8014800b2d343ab802b000e007c5f88299004232343e090030cf2008c00680511cd2387448480bf0bb6003c7e28215000a3e747a58f35024a006400381251e6a400c01f801d0cf239a470e8909017e003c7e282150522003401a82871032018406c818f1b560edc0c1882f01ea2dec2c48189012a287c41183cf1f0e166c23d8c9500360fec0298c4f06d500667178b6b0af206344178dab018a03d43098b7b00da040466085930032062450f8089012a030c7c38bc91cfa0102015ceab0fa9008e80180231d561f52011c0dd1e6a007c7a5800d00a239a43e08e1d121202fc0158dab030620bc07a8b7b0dc61a9447f8bf10cf2049464685db001e3f1400280211f3a0a6401d802317e200cc00385cf0b8a0a4401a82ab008a07d413888110e921cfc0a68c3b048e0b4a011ce2f0046184c1e7806d0a9a00640808189143e2f240448fa51cfa034201dc02b0dc61a9447f801f17e20a6464687c100661714003829100a2011c022803b0e7e2042023c0dd1e6a007c7a580511cd21f0470e8909017e00ac6d58183105e03d45bd8007007e2fc433c8125191a173c2e285db001e3f14148800500423e7471780230c261f6c1e7806d0a9a00640808189143e2f240448fa513fe3ec47d98bfb00c610f403880aa80772fc401a8271103212640238c3b022600ea023cbf1080209c417d8c3b07320e7453186d6808b173c2e2821517e2307c0e981dd03b612444c7855d16f900ee5f8803512da05dc13882fb175500ae00f8bf1053232343e080dd0066001c7a581251e6a173c2e285db042a0a4401087a3169a02ec3ed87d508c602cc07c8eab001a01447348e1d121202fc0028e2f16d620bc07a8e7d10122fc424b803b03e6116c6cb8e95164a21c40158127012500ee7a58b7b20062fc424b8679001e3f147ce800d020233042c980190312287c0448081202601cc182839b1f0e083450b4033800e11c4277896c80572a4c46a83530c06214a010c329169a1d5c0068051000e32341488215008e15c43548299003e2fc401f80210b36023c050803b08f632540b5847110e600ac30780570176032c45840218f82007c5f886791e96049479a8eab001a014464690031cd2387448480bf008e3f1400285db0cea3e1c02e8f8700b61f04003803f001a0144646801d003e2fc433c8f4b024a3cd43ed8eab0f462ee44ea8291042a400c7348e1d121202fc5a680471f8a00142b885db0d5219d40ae80bb101e00cc23180f91c5e39f401082b701322dac4048a61030e06ec036833b0aa6226c0808045179210ac0438189143e022435e82dd173a3a4c3178673113e017c1578af902622c7c57b81210205017e2198661144e17a202ecdab11fe1b8c0bc89ad0306322c5838d97105e20442d381f301ea38bc44d8101008a02645e4842b010e062450f80890d7a0b745ce8e7d14c1016e00f8bf10cf2001c7a581251e6a3aac3d18bb9001a014464690031cd21f0470e8909017e001402385710bb61aa433a901310fa015c4078e2f1cfa02645b5880900da0cec2a98137020201145e4809080af00344ea815d02b61b8c54f80f109ea2a0453c826e803f00344b9801f001e1ebc3e8816e803f1f545f740158f82036c5a687db0fa20b5400682cb099a2fc40008a3f000e00fc148801f143a30d40b481670e4e2a0c28d85ef161225e400a86928097085463e4047801e2852011c00d0fa21f643ea805b01fe1f547558e1d121239a405f8bef000a2dac41780f50e621f4400687d91f0e016c1658fc5000e035410a808f053a3cd401f847b0cf202347a5802308da25fc4bd887301e20ecc0239013010601b43098dab017604b42f940239f0e001c23d803f17de02840b58215192a023c2cd829d001a2a0c5098a0f16b6008c0378471021e2b2a015c00708f6023c26d810f05d201dc2f7802a808f001c047829d0b36245423d803f192a003419285ef0bbe00ac4d6806f00be043c41680b511d501067d280d080670ad42e785a9066d00ae047847b020d00564bf873508e1003653d802b001a015c5f8400d8faa2fcc003847b002a0104015804b00660a7400682e91812))) (q (q (ReplayFast.packedGroup 4 0x3a004c003003e2fcc23d803f0195001e003800905a9007e5f787d4800b0014024401d800a027a00dc0050139006600286ea802f001403c4015800a02da009c00500a900460028b1a801f00142fb4009800a00da003c0050059000e5f68beb0da2002400280030062001a004c00500062a7c0b18009002e25145f985a1085e001400187d9128a005c0b1844d17d61a542fb807f0072167430d86648013001400188d317de0024147801280130014001844d000e1e8c5f880090a622a7c5f586d1002a0bcc008800f084100560028003089a00241f14013800a000c4698015089a001c00484df07c60014001844d000e1e8c5f880090a622a7c5f586d105e600440098420802b000c10b87f48027046c08e86b680230014001894302c61baa004c00317d61b4400d8afd153e1ee463f86490ca623fc57f8135000e00244a18a0117a90026002800302c61baa002c021000a004c00f8bf30b360ecc5f688ff00122fc418f87a30022322c5838653002a007c0258018802b2fac00a801d17721ee403e85ad08260e22008c01f17e61b44017802317d50026002801f17e62fb401080130022200c21a8009005e127200fc025005630e400f85ad00520014292802100561ba447c831f00262a7c00e8bed0fea1e8c50c88b918921aac5dc81790842) (ReplayFast.packedGroup 2 0xc7c06d87c10032019c00088b7033a144c01f85ef00b2304c0028a890d26025c276401797da009c008800c8013000c0048007003e002c148801717e6023c01080a3122900860038bed00361674007401780222fb2004c00900222fb2004c00317e611ec00f808f0176001c1488bed003600242f982eb002e)) (q (ReplayFast.packedGroup 1 0x7c051801700160a44008801d001e2fcc006846d08d600544cb859d002602b40008003002e2fb40088bf3001223fc003801f0fda026c2ef400197e2) (ReplayFast.packedGroup 0 0xc5f680070036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a408000000000088008000000000000010008020000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a408000000000088008000000000000010008020000060200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a408000000000088008000000000000010008020000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 87, 100, 159, 171, 175, 219, 226, 229, 231, 235, 250] 0x40008a408000000000088008000000000000010008020000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
