import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x5a034)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf03de)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12c651278)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b9370)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x144e82502)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1408d0)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11e635270)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x133e604be)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762744c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe65c5388)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c516)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12589a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13ee76282)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x125e44274)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf4de2258)) (leaf 0x1101c7)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4d81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13065927a)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c578a7)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114e2226a)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d418)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x124818)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be70280)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xb7d68236)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12263d272)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1576a7290)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x131832)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11a62d26e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1298a2)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14685c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x141e7c4f6)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc0d7a2f2)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x128649276)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf8dea25a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x72064)) (.fork (leaf 0x1be2844f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfe5f525e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13d84a)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x113e2026a)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x145e84506)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd55a3246)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13ae6e280)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x139842)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x148860)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff260)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xcdd94242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x118e2a26c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c738c)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x14224447889) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615266)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x20220438841) (leaf 0x140e7a284)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x11d88a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126e46274)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12d8aa)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1005f93f0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc9d8c240)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1722dc5a8b3)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13683c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x128820)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1338b6)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13d673282)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb9d6c236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a8c4)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12c828)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd1d9c244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x137e684ce)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11c63126e)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeadce252)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x15069928c)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x142e7e4fa)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a64d276)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x5d03a)) (.fork (leaf 0x1be2844f89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfcdf225c)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11f80e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12d653278)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1358ba)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12781e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x145683504)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x108e0a264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd45a1246)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11f637270)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xeddd4254)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x121892)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2844e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc638a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14be9028a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2bc53827) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb024a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf5de4258)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x15d6b3294)) (leaf 0x2023fc7d8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xffdf83ee)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13165b27a)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11562326a)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x148689510)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd7da8248)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12363f272)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x149862)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105603262)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd0d9a244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1376674cc)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11b62f26e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110619430)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14267d4f8)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e80c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12964b276)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x14b8e6)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x79072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfedf63ea)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc758723e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12f65727a)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11462126a)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe35bf24e)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b452825) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd5da4346)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b66f280)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb6d66234)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12163b272)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1566a5290)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e00260)) (leaf 0x1de37c678cb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x102175) (leaf 0x13666527e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13783e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc838e)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14d69328a)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a453889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x134838)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14167b4f4)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13b846)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf7de825a)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0xcad8e240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14968b514)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd9dac248)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x13de744e6)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbbd702de)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x3c43a8730e41c630851062))) (.fork (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf3de0258)) (leaf 0x38c3986b0c818e30843046)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x106e06262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd259d338)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1386694d0)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1388c0)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12a824)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14785e)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x144681286)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5b036)) (.fork (leaf 0x17e2844f89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfc5f13e0)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12ce52278)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13583a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x145683286)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1328b4)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123896)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x121812)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13466127c)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668c5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x117e2826c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe6dc6250)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1458da)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xdb5af24a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x13f677282)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbd5732e4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x125e44486)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf55e3258)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a8e4)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc8589310)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130e5a27a)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc037e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148689288)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10ae0e264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124898)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x10e195) (leaf 0x157ea8290)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(bitC h 9 1 0 (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xba16c0e81b)) (.fork (leaf 0x14e29451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1318b2)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x122894)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13766727e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc738e3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11ae2e26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xe95cb252)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1468dc)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x110619268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdd5b3364)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14267d284)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc157b2f4)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf95eb25a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14b866)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x73066)) (.fork (leaf 0x1be2844f81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc6d8623e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394568a5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe2dbe37a)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x146685286)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x109e0c264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd5da4246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e4da)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x1398c2)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1488e0)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13f84e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118e2a452)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe7dc8250)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14ce92522)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xda1ac32863)) (.fork (leaf 0x1622a453889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10e615428)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdc5b1360)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14167b284)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbf57723a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e4648a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf75e725a)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294)) (leaf 0x2023fc7e881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x130830)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xca58d240)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13365f27c)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1368bc)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x14968b288)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10c611266)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x13de74282)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba56d236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124e42274)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12c8a8)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106605262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd1d9c336)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xb255d2b8)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x138840)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x150e9a28c)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22e454889) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1438d6)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13c848)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc296)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x6a054)) (.fork (leaf 0x14227c4d81f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12f82e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11f88e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11361f26a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15623445883) (leaf 0x145e84286)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10960b264)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd4da2246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee5d53a8)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1546a128e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c678c7)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11862926c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe75c7250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14c69128a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb035e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x1428d4)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11d80a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126645488)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12d82a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x15deb4294)) (leaf 0x2023fc7d8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 33 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1005f925e)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120890)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e84c)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec568ab)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x115623444)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c1380)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431823) (leaf 0x133836)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1418d2)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb956b236)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a844)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf25dd256)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)) (leaf 0x3f43f87e0fb1d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd159b244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x137e6827e)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11be3026e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xea5cd252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14fe9828c)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x110e1a268)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x142e7e284)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11e88c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x129e4c276)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e8ac)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xff5f725e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12fe5827a)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114621440)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x144858)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d452825) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd65a5348)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x11b806)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x121e3c272)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x156ea6290)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x103e003fe)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcf597242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c728e3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1378be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x129822)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14d693524)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x141e7c284)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc05792f0)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf85e925a)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294)) (leaf 0x2023fc70881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14620c11803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xcb58f240)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133e6027c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11762726c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe65c5250)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x149e8c288)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12422)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12581a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x1111e3))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0xf45e1258)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292)) (leaf 0x1121fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x107607262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd2d9e33a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x140850)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11de34270)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1478de)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19226444809) (leaf 0x144e82286)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12be50278)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd296)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18da232c7ff093a18840ee83e488ab170c3d186e4886f04cc40243c18782201a097c12f100910d61538851055110ce109828686a30b541a84431853a0f942e5863e879f01241e78806885f0bcc17a84b4877b010c1de842b8f4e201a214c7ff0726131c253441f90061f14292440f858613c421f8438881b032c15043f988c20a1a1fbc4d509b607121fac45f09690fce103820305110fc640086450c8e142c28987a10f3a20642a283ef8a860f921f6c5810b0620621f5c63b114e18fa1f4c7a70f5607221f3c6d90db60a1a1f2c6490c860a721f0c3930c92188a1e8c25306310f0e13283bf86820c3a0e2c697077d070e0e181c505050f061d6867f077f1a6c14e43bd808a142a1dcc4bf112212e21dbc8030686014408343b58f6a1e9c18a43b386860c3a1d8c6550cb20a1a0dfc1c1037e0a0a1d7c803021e20f408543ad900e19ec110867e875731e4644430d861a2b521d4c30d15a50e9e1868ad0871f0c34567438b861a2b3208cc11913c90e2608c89e2870f04644f043858232277a1c1c11913b90ba617489d687030ba44ea437f85d2274a1bec2e913a10dee17489ce85ef0bdc4dd437985ee26e21bbc2f7136d0dd617b89b486e70bdc4d943718672256a1b7c33912b10db619c895686d70ce44aa4369822624e2195c32b12510d9e1958926865b0cb448d433b865a246217dc90b06760bec47e4363867623e21b0c7fb0bb90d763fb83d0804b1fd4012435b897e21fc25e435983760a0a1abc45909790d4e261844509490d3e214842b10310cbe57685db15dd0c36564800115950c264de844d137d0c0e11b822480ab0f9402a880285ef26bc16189b085d3272c4e680cd88ca119c40180cd10150b764f389e905b712143ff411993b20b244ed4095812a2612005c00b132a261416d800b060a0ce44ca81191296256c4b6800b132e25d44bf42db92be20dc4b04119930a2504416894280170d3c08c833912ba0c144a7832f127e0cac49782e905ba0bdc181830905b6002c6438c85117d002e00588cc85b70b6c46d430986122392181c30311e50bde17b890285bb0b7448942e9861a248208cc339060a044c195832d12e225cc4b0895b129625344a1893b1252246c1a982fb05d223ec47e88f711d60464474435392161034483434f92ea260a19dc33b11ce0a7c474433b85d223aa19cc951058a254a182c113065e24f2089c33906760c1417d82e9121a243c48388fb11fa23dc475811311d10cee196891c86730cac495432f865e0cb4186891e865f0cac496432d922a000c48b432b92460b04492430d85ba0c1448842dd85ee0b7448042f786060bdc478430386120c0c471430986120c346428c8311790c3600588ca86130b6c46c430585ba0bec47f42dd85ee0b7447742f786060bdc470430386060c146418c8111750c1600588c886070b6c46b42fb85ba0ba447642dd85ee0b7446f42f785ee0bec6408c7f11710bee00588c685ef0b6c46a42e985ba237417482f718fa31ec45a42f78016230a174c2db11a10b7616e82e918fe31f445b42e98016231216ec8d305b71fe4467400b8fea2302004c00910ee002a16bc00910ea002a16ac00910e6002a169c00910e2002a168c00910ce002a003c0091096002a002c0051052001a164c005104e001a162c005104a001a001c0051046001a000c0011042000a161c001103e000a160c001103a000a14fc0011036000a14ec7fb0fee2052144c7f90fea204a143c7f70ff62042141c7f50ff2203a13fc00b0fe60022136c00b0fe2002212ac00b0fde0022127c00b0fda0022126c00b0fd60022125c7e7001509263f2800a84831f8400542398f9e002a117c769001508ae2f98006845317c400342278bde001a111c5ed000d08862f58006843f17a4003421d8bce001a10dc5e5000d085e2f18006842716b400141ff8b56000a0fac5a90005079e2d3800283cb11ec00341e388f2001a0eec477000d074e23a8006836b11cc00341b388de001a0d7c46d000d06a62358006834b11a400341a3886a000a0d0c433000506661fc8006832f0fdc003419387ea001a0c8c3f3000d063e1f8800683170fbc003418987da001a0c3c3eb000d06161f4800683070f9c003417b8782000a0bcc3bf000505b61de800282d70ee40034169876a001a0b3c3b3000d05961d8800682c70ebc003415f875a001a0aec3ab000d055e1d4800682a70e9c00341458716000a096c389000504661c2800282270e0c0014109800e0e040024103800e0dfc00240ff800e0df400240ed800e0dec00240d7800e0de400240d5800e0ddc00240d380060dd400040d180060dcc00040cf80060dc400040b580060dbc00040b380060db400040b180060dac00040af80120da400540ad80120d9c00540ab86c6002204bc3610011024e1ae800881130d5c0044085860a0022041c24f001101760c2800480b7060c002405982c6000202bc15f001101360ae8008807b0354002403b81a6001201cc0b5000100de0598000806b02c40004033815e0002018c0ad000100be0558000805b0174002402b80b20012014c0570009008e01e8000804300ec000401f8072000200ec0330009006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2022251c4a30ffd127624e87fe894b12943ff449f893e1ffa375c6eb10111fee16b87e28f271e4c40647978f2e20323c7c78f101915c62b888048a17142c40046e38dc620223cac79510191e463c8880c86230c444064615826a201209bc137100904ce09988048ae70b041e243958ae620121b2c00906c90dde401853508e90db6404874f0d4a19a2196c3950ffd018e1bb8063134626944cd899912ea1ff404c8985131225e4196895f00de2582031c36d130a1fec3fe897512f20cb44af806312c108165c78615172101d640583471016032c102407380ea01cc14148119436132c50e445588aa2022357c00906c90e3614f85f907420e321abc4c306ad1a9e35386af10310e961d2890886db0db44c6432386463132407c32318951fee1b6898e8f6f1edc49a47998f32251233dc8070b861ae433d47f990020f343fbc8010a6e143a341c807046e170c34147f394da14ec53747f1900214d422285128d3b2e3c34e8b908fdf164c1cb84be8fdb2abc0a68aac8fd729ec53e8a6d14de29844248a588fcf2cfc3258b408fcb1aa440c476d80aa0144292c52510051d862c9856885eb1d8417a880a8d8f032c154465b85e60efa2cec3eb05522144153459787ca1db414e458b8f421e7440c441f834e0892200c22510a50efe16c885486df1a6434a881886d3195c32d8339877e2032182c80307c6107a0a6c597100a05342ce880285fb03f407d828285ef0f8c20a42e988c612d210ac2150d3a201a152c2a51015081617e86c684030a7c1c641198b1614cc29541139002144c446850e80b3110c28540398072016414140959006116c29a852880ff0814100881680171f943f3811905d20cac4e482f706de0da40058113060a0ce44d58999135a257c4ba809512be2664498807f0ff9025649c894d012a25844cd8401128502564ad894912b225bc4bf809513210da61b4896912ea25f21b7c97506de25fc4c9800b13591f9e16e89f28fcb27d4502437985ba27c2195c3790fca0db44c9832b06de26023f2c9a906da26344c289a7133620e44cc436d865625d44be432d85f62592195c2fb06d225aa17dc36d0fca1f9c195832d074a0bea3f3c7b7126d1f963cc8946874b24141d289068fc32aec0038abc8fa32bec0028afc8f9f17ec58547bd977a1b145df45038a06202460f87511839140e60e82e5183d0c8e1918c490d4a311a191c8090a0631241918c468a07140c40647b998d20b5c635437198e20024639436f86d225bc1b88799060a252a1b4c36f0f721edc1b447b98f3225223dbc931100224cc1e787fc865f2bbc197880b03022bb2083c10710051ece40087a50f57112c28547a99006118c2c7852c8f33250402a89428ef32ce45a68b4f167e2d04599885b16551dce22c84ba8ee3202410f82170dc51db62de86268ed71adc35a88188ed30c8c3b883168ec714dc29a83e48e7708a414e47378c8218ec10f839905391c8e400844b10021e942c285108d6714444004681900e0f3435986808e3f200c1eb8417032614aa38bc8010f4e1432384cc0305723012380c801035e069428646fd897215340b5829c8d03201c33c88ab0d011bde0c48197082d15162a4854508e119e633c88068a131424400454d896a06a425c45498a9215341f246e58b36117425a46e1971e2e442f586b1100d1b5e406878f11561e5a1acc1b706b1043e087880286470c8c352880886270c4c40646c782fe0a82250c4a10ffd1a963d988008d47032408346a185660ad4144406980ca01a4141465384e209bc14146518ca2194c14e41858832061420a468d8cf6201a33ac32104b20c62334c6e5101119866018731180918d635686b3053918c635686a90d660a74268881885270ca40b886e1052518be4058177056618b6155883b054918ae26e84db103113fe405880309fe118c3e183e70e3918a6627834d18a1140e6238c490a061ea4403461d989e0d24628456f900a164427d856e8c2b1a8c350829c83cf18a40f386228c1f288451b460b87ae14aa304c805090215ca303c683100d180e2eb875f08cd1666129859889ff200c2cd83dd09fe126223dc7bb08f504c609888048c03202c3e183e70bff1c8445387248bfb0bac40b41b5836a1ffa0d0c1a3034117ce24385f1888210e220dc1830316106a2f7cc3105a630ca2f6c845026117ae5c78209172117a66018c050e761cf414e45e7853a16f434145e584a620222f1c7bb0bbb1efc23845db8f26227c3cc45d196c62dda2d9cbc905a22f2a2d3cc530b4d16b6132830e8b57218418a452f8a5e200a2d4c259062112be2578c5c8b4f12bc62d45438a86201a2d1c47f08be103a2d0c7bd0f6e20622ccc321062d154e0b885528adb1f543de85990fd1154e2e38808836b07740da849c89331264401434b989e0d2c6284543839a21340e74523898a132440c430785a60c1a28fcc03056e3012183c2df055e0b9c1834503988e0ca462444f38c8221fc31f44d58c3e22a430e44af98ae0b5462c449b8c06184431d44998f86118c29244778cca11da24bc4611015123e2b6889f0ae51216323874b0c4111ee3df881888f32014079812e8343068424f44778cc60a1a23ac8030a5e22742934473896a225425b44718c8a191c40c446f8bb6202a236c7ff093e225424e446b8ba618da234c295109a0a5a233c6391152) (ReplayFast.packedGroup 6 0x203243bc80d06860c3c43ac0f901ee0a0a131c2630d4b0c8418c462d8c5a202a194c6a506522022411c3fd0ae508f611e86b9100d20860cd819d0505207e36986d5050d2076272880090371b4c40ac5d30b5d1f8e5cd8b9d0bd62e0c5b28b6e8fbb2014240857b0ae11f6640582b1066a0aaa3e7c80b068e032415043758bde20dc53c86df061a2a341ba86f1107e29941c28b210e6e213453d872716961cec2e88a9116be2dc41be87e916462cdc5a68b6116e6215c5c4885f173621845d48867074e21cc5ee84af17d60e245fd83711816169c36888248f9b011c04747b997ca2fda1d2cbd9176a0e923dbcb9317491e665b58b848ee72dac5bf473b968a2d6a39bcb1b165d1c9e58d8b34870b1ee41c246f18f721f3a36fca73151117ce5398a8e8bdf291c52e45e1948e298a16ec2dd146d0e2e4fd8a1086ff27ec505436b86d6208c5ca436b865e20845c0432f865e207c5b6432f865e20745ae432f865e206c5a3432f865e2054598432f865e0dac1bf838b15bd0cbe1978b1c86d717841b587b71541178628187991515140e1c1877314e90e0e1bd873b14bd0dee1bd873714910dee16e872714710b76032838314450196032837b141901961b982dd13f900fe1608065008603c401f43d385861b5428085f285af160c16b86b70eaa1ebc3f143638f9a1b7a1aac7dd0bc10c063ec83d282eb0c040ba415b86aa056a17dc2fb13120d8c37889a086e70bec1b985ef13150c8e28183228f7b1ef419148278a06209a439c7bd104d21c66008c1090df2ffc60848699802303a433cbff181d218e5ef8bf090c32f7c5f7485f975a0ea242ecb8d174121665c58ba090af2e345cf485597162e7a429cb6316f1213659d8b5090972cf45a8484596762d4a420cb3d16a520fe1c78b268fdb1fb4593430d952a0c3241dca9706191f9654b87e4907329ac53f483794d229fa41aca6b150120ce51f8a5286cf0d9c517400b945a002c50b42fb90660bec4b3483392c625ea1b8cc6106e120b662f837087133184632438198be3192031c06314290de60318a1286cf018c0058a1886570d9c4ff4063905a0de41c4838100c60cac4e3482d86ce280a414c36714010dc66318370895f31542574323988a0c8a413cc430645203e620880e904b30fc40745039836140a3decc190a051b4660b86d0889f305422743a997760ea21d3cbb9074d16ce5db85b30f7a2f0a2d9c5b3179d208e5be882196d2207e5ac881d9686206e5968815865e2c621c7cae9071d1fb6575838e870f2b9c1c347e995ca0e1a1c2cae307091f4657083848f9f2b741bf432f87161f3c3e88adb065e2bc23e8c7d115fd1f3e3e78b0c861b2aa418647e595560c321becaa706f90dd655283748fc32a8c1ba47b9953e0daa1c5c7b707161ee454e87ed15611ee63f08abe8f6f2a1c3ccca710ee7296c39dca450e6f28d4393ca1f070728241bdc2dd13f10dce4cf836285bb1bc416e838306f627044ce837285bb0b744f546f1930e17be4b18976867723dc19d43ab91ea0cea1b8c3ab06e21ee4637437186e231da1d5c3ab0bde1ee463645ef86e231d2281c5ef185e140c61245ef8bde30e2368c6d1185a140c61146d18bde30da227c44f1856140c610444f8bde30d21d4c3a90f7a2f1a1d4c5b317a50e9e1d387bd17890e9e2d98bd0874b0e943de8bc0874b16cc5e6438f871e0e941978af8874b1f44583438f8f9e2c521c3c387071e0cbc57b438f8fa22c121c3c7cf16250e161c28387065e2bd21c3c7d116050e163e78b1086ff0dfc1c2832f15e50e163e88b0086ff1f3c587430d861a0dfc3f68ab886ff1f84563437d87520df43f68ab686fb1f845624375874e0dd43f68ab486eb1f84561436b871e0dac3f68ab286d71f84560436786ce0e1c03189c506fd0d9e16e89ee86c70d8c1c2837d06ea270a1b1c2dd13d90cee1b587990f6e0d9c19d8363074909ae227880084bf09ac405825f0da22022377cc2705ea30a2358c6d5088613c421c415f8dde1bc439b863702be1cea318c6b10c6102de16180db018a02da341cb8f17221b843f243c984621a0a1e2c2c107920f122f8c4c30ee515b63628224862f20340d58321062d144e16185f087870b04028803e83eb0b0402181ad007d036616180d9018e02da0f3c1f503cd0026004856c86a70d4c3ff4159829a05620fdc3c3101900b60fc885103f500a6014802d03ed04d64028131107e04d2288c8010a26220428846db8b3e00243b286c30fd106860d087fe88d311a440445a38db6168a247c48f10090c5618a880c861f0c3c4064725862e2032150c2a1101514b629688028a5314a4401450f8a1e2002286c50d1001169628988008a5714ac40145278a4e200a003c0070b49129e25387fe8393072440345af800216ba373c6e710111c86393880a8e3b1c8440545f5800a17d2364c71d101515ae392880a86bf0b5c1af408f811e1ff21fdc56b10090b1616283fa8cfb19f4403467f8cfe201a1ddc00307750b4616886c885230a44404447d858602da0e5c1cb100d07360e6880683a3074440341cf839e201a164c2c908f9204e160803e8117022c3fe408d811a1ff2048c0910ff90a5614a8808852f0a5c40442a38546202a155c2ab10150aa6154880a854f0a9c4054439858610e2085c10b100505860038160821b043440146e98dd2))) (q (ReplayFast.packedGroup 6 0x25fe16f8816920b20140a3890492fb10b4047497b830e064c20b47f590160d1c3fa49798f4e143a4bbc4c3053925ce26284b892e3075c0ea862c92df2ff443888f312db302c606851f17e62fe2024c9670fee201c02485428feb06043fa496b8316060c20b49699016030415a84348a7f29b429f8a6e92cf200429b83cd1111259640085810a6614424b1c32706bd0fa631682a903aa00cc1f4854292bb2dbc5c18b969113200428688890a1d182e40183e50ec6182a4adc3dd0a49256661d893885f725d417d49578d420aa2142c285055125561cc807492a70cb4045491b853a000c1f9453d923620021d5c3e508e2108c29e800686770eac196833a803b200448b8535088a007428683cf011d254658f8b3289b3286c26c8a1c8eb3202c30e8b75170e1d6248bc8010a6a111448b850c8053023c0458029003a0a224a7c47111c5253660187451809252e4038047040e150a108cb8f04222e424a4c8010ffe04fc48a844503ba12924a3cbe717f11fd647882a482e7201c2e287f502e524761c0882c897b0ba423184bc9223290c52549078d420aaa23ac18f12390dde490821906ee241c40188010a6a0ddc3e1880b06920bcc23a818110fa1af431e86471221241e401845710fa12dc26187fe86ef200c3e1880b1002115c1bb8055120e0862488c9110ffd25161e5881e92231a4c222891108f51506536854114dd250e066871b0302250a498cb8f0c6a2e420c7c199031e19fa483c3490d1e0e8c31b475990ba1f8c42f89068d3f14ac0d785248d27200422285810d65064630381910d190c162db85ae8233200c490880500da1f1408c89311001046611286c503de07ac0cd819d05fa0c1449483e3100203342958537053a24042e582f50d260a8434f875d0eb21c143c9879d10061e8408c8818926308c440388030f8a1e9c46789309287202c19a82b10549241e4308ba91272241c5f5494181de03c414143e9803e0a0a017c2f5005e0b62149c63b114a18f2017c0030f4e1e94403880904620b943ff83e10aa60fa400f8047104200bc14986a10ebe202a49fc3990c7524f61c9875711c517661cc83050c7e03342ec82a09277200429a89149273202c5fa851f10ce2fec60588f2926f2b5c2a98ad8926b2ec411e8bb292672b5c2e28ad891e30ac44784931846208f41e0492f8b861bb2496ca6d0a9629ba495c13d0276205a21dc43b087124a63e283e3060a06bc2954921901a24844948805101a03f407d882092530c3c0ca834310060cfc405833d066217f40c644bd82ba12f22fec0d501ae201403683e5124608941168235047a1ffc1c986210eae24a4402813501ba04ec2fe82d892530e6c231875f098e12da491c6c507320faa47cc85d0fc6217c5d48861074e23e2486c533121924860ca818d10022034491830f0686200c19f880b0f920c44402806d065222cc49487ff1166200c118823d100e2484231852d0a6e249a494c2250d8a20bc3af889c924f0a742cb85bd124b21e43124923901a201407d80fd104122de401891f0ec622da490c8030ec60f9448ec91d0a55247e36283a30c75247640383cd031219fa459c8030a6a22ca48dc44b0ffd24661e7808a922f0f3c0454915900204fc35984450ffd02964cd8999013e0294144491388720a1a0e9c1d30d6524462c186b2921f0a740e285cb0d25243629c881892172e1c5cd40418082204a484cb9b1751241e1d38bdc920b03740974903829211e2480c3e5053a172c32048ff8b7e188a47ec49f02ca129247dc889094123e64338bdd11e623de5f588f597f6302a10ac215051123ce43986d1095e20941c085a7105923c6157881691df14dc14e48ed819a0a82176c2ed101523ae0a8881691d320143ff83930e9e112c26384a308da0b6c09f813091cf11fc241828691cb292c53048e38c42228431148e1879615ca46fc277055523761d1860291b714dc29548d9834a144246bc391050d0bb615782ed0551235629b83db0a55234e36083e307461052468c06d04620892467c80308ae14d429648cd83ca06cc29645e78b86059e30f81670c4d0f0640383c1038a0f342f348cb900e170c3d8868c91930db416f831b102d04ce402813b028604ca1b6c8090b86112c1b647b5900a04ec0a0861486531ed41948806918f142c0c786b28dd7202439686ea80eb0fac03a482f905e200a462c8070f6219ea461c57b0c1123061878343100522fe033806b050522f60b4849c91770a1c2468200917303e407b8820916f200c296852b08ae0f5c1f248b590061f0c417876307ca22ce22d852c88eb0a840f980cd00aa11d2347c1810d1e07ca2bac57b090215d20b7c80702de080c0e848a985ea0bc431b40a981c603941ac40a78152029c40b48a78ebe0ba2246c48d09160a1a2dac5b50b9216ba37ec75b099212e22ffc5ff1015086e31b863b04361bf244fc489090e0a1a17fc391040101d640580cb068e01d431f863b03020bfc1504513890e144a44ec29d07ca173432046eb90121bac37485bf08920a72111c6e9044619a244dc76307ca1124286435d900e01241ae48938d9a1b3c143488d8b7216ba440c807079a143c0cc867e90ff03743ff857b05b60e52417c3d70a6e14bc449852a8e5b1cb4397829c821f097c128826510121e943c8404980921ff2086c803021a20bc08745998b32) (q (ReplayFast.packedGroup 6 0x30ec4008a41126a1f9c3d387a50fe60c24419880716ce20245f18379065617ac4688231126e147c4b18a29141e1b14123823f048a150c51e8a25130a075c0ea8a4f14760e8c17d8a4b116a0dfc5308bf50556262c150860f11e203341ba80a106b61dbc26581590a59056e3ff8803100a20043d387a50f420ca43ce880710122f8c468815b05ea0bcc1d1891f116e191c32287bf08f6160426284b708ae0eaa0adca57100620140cd819d10021fcc5208a3306120cec036895f100e2344123898505f620a40318367106620dc122823f0d8a063449b82310bd62d9c3f3893505fa30ec58b8b2b0dde304c5ea8ba3150a0b6417082df13ea0e2c5158a3d149e299453d8a910fca20fc42685d110aa217c430815b027e04ec49588f100fe0cd42a18351003e0f3c29d88210fe200cc15487c3105e14b438a889c82b724dc2f587e71656200c30e8a9906fa1fa45918b37169a2d845b98b8717362ea41d38bdd17d624e41d188b482b314ec0b0401d90062484402806d032a066c0ce818d05fa20043ff801d0c920e4c0ac87ff031a00741c981950c9220140cd819d10020c2440187f3126a290417e8c3b0fce2c5c5958a570dde304c490806d17aa28cc5d18b57150a056c3ff801d072606543248921100a01b4362821912460e6431d863f05ea17640af818105ea06341c98649000603b4402819d03360bf43ab83530c42079c403836113160d541a487db0f2a092412087d682bf0b6409080351042007c263897d0775056e4688225100e2d9411e893311c60d4c31283370e9e1d542db8be300920b6409080dd05b62a6450389f510220e6c263837900160cac51483b9097e12e44198a0f147a11743b28837144a293c1868a3b14ca20fc5258a7b109a298454885d114ee0df454687e90fc22c8c3e88b37163e2d345998b6116922d7c3ac8b7b0f8a1e4c3ca86dd0fae0d8c3ef41599016248c3e188d1044a1e4c3ca8807047a238c1a984850eaa023416c82f50736200c1f5863d04961c3429685390a661af440c408d81ba0b6c1cd88a68093200417a82f30736131c25b84b908ba120c24a8491050e0f2c285401d8ffe20140cd819d1002063417e819510062484036808d032a04645bd88050336067440087ff0612200c3f9818d126a290417e8c3b0fce2c5c59589210c3a295c3778c13067601b44af8bd514662e8c5ab8a8506ee08943628247130a0bec414806306ce20cc41b89f5071628ac51e8a4f14ca29ec54887e5003a048401a80dd05b62a644108a0706fa007c40883a306fe1fb44a98a250c1e261c45a884d147617bc5fa8a4b0dbe298453b8a8d0fc20e1c1c28b23163e1de45998b611692214c5af802707ca0a74279821f042e301431188f90e9e2f8a00ec80500da0ddc11282470d8a1ffc0ca8803003a24ec4c98805003a04fc401893b124206543ff837700da0894122823f0d8a200416c875702b20b7c495815b105e01240ea87d882b71b141f280250539056649d8801032a2024391853d0ec614dc14e877109e5023640587c3127a1e4c02b88d10606201c23a892680af202c49e88030f861b1441788b5113a057c1cf870512b61802013c4c308ae12fa012c91f09e61d7c2e787d8803b20144908195031a06740cd82fd0ffe0ddc0368225048e091411f86c502322dec61d8b2b17462d5c5428437011a1f9c58b880310021fcc52b8a4114660c2419d895f130a0bec414806313ea0e2c5158a3d149e299453d8367106620dc54887e515320df43f6884d126a18743778c1317aa13642228535127a007448b8a250d2622243598bf5065a009451d83cf0b06009c525808f02b6298402b8a7702b22a3417987e105b20e1c3ab8b23166e2d345b088530b8e0b8416f881711e20b5419a82a907d2033447185dd0a59171e4048be1129a23e45af8b4916662c7c3e88ad70b8e2b62046c993048e091411f86c5100601b416c8757132a0b8416f894f031a06740cd82fd032a01b41f2829d132e0cb44a9808d003e015c410881711e200cc19a82a90f86259444e49978c46085c279499590022024225894f101206341f2829d0b7e088c37186230d961d0c4a9801f104200cc21a499385ea247c1d18991930e0f924b2c7070f2523fe1f288ff0539253e1d1898686ef065408c87ff100a20040c68803124208c411e8807066e259c493893b088a14d44b286b3129e20040ca82f506ee233a4a7c94f01ba0b6c4c7494f900a01b421b85830462201c401892105b21d5c16f894f127a08d4116880502a2050c40b88f1066a03ac154494f8986233c22b835b0f7e1eec249894e931f130c22b835a924f0f94493498b85420aac019803d10420fcc4c545d98d8a07bc2ec48b5916a0faa4c6cb5f11f32dd45c388f8931700840fb498987ca0a742df8626927b24f440149598d961e4a30ecc510c3a1f0c405493d8f8622ca492c0cd06b51d9e49286268cf70bd431d434b8dde304c405834b020a25621a9c64912790cde40388090e9e112c2e1867b08aa187c1e58391103d04161a0831881571ffc261844506a621e4253408390160e8c0558801027a04fc10c87ff00da111448a850b035e0f3c25b876705b20b9416f849d065a024404188f112560cdc15480c9020a204c410498792d625ec4444983898624540d7835a9303041401f416d8dd2207c0bc816d0829) (ReplayFast.packedGroup 6 0x12dc17a875f055103b640388d10d8a261c01380570ffe0b643ab814907461b144c380ed0d8a05241d18801027e1ffc2618983122a1114041848303ca142c0b6880881db0f9414e84f30b9e1f3c150898110410106405875f00821b144688225047a22040248927100d01063af83a3130e086c44e889500810366028803e811b130c38084be80ff1754143405787d61d7c1f280498986010622c84b6804f1b1417a812104360f9444a8915035e12da012c805003a24845ab80250092009c07188210082234440387a71001009e0c6880302de009c4054049804a0634401880500da00743ff892116ae012440587c300ae037407182db1042263c2318499008214b44688225030e201c11e892680af24844018b57003a0094024880b0f860654402806d026204f409d88010f4e1e94194893d100e202446882310d8a091402b882f116a22741cf863305ea0b6416f807f0a8607440218171051a20842d782c308fa0a1c066895a8093201401380e31042010446888070f4e2002020c06d043220043d38329100e07d402181d90399009e0ca818d0fce24d458b88030c3a295c402806d13ea1ffc59586ef18260cec4af8bd514662e8c5428131027e04f409d8a9b1002290418487f30f4e1e94194832b100e2d9c4048be300c617ac468893706ce1b1412382451066261441b82fb061a0e2c41f8a2b109a28f42e88a4f14ca29ec548837d0fd22c8c59b8b4d16c22dcc42b885f10c2009c403823105e60b6416f807f0a860744021828d01b22082013ca0710220e8c1bf8a250c1e22d451d8a4d14c229dc54687e10fa22c7c5998b4916be2dbc5c48b9b17520e9c5ee8beb127230ec19f8318804b06344018805003a24840128027100a01b43ff818d072606543248003100601240c686491006201403687ff0d8a091c11f82450432248c09085d9073218ec31f8181011a063432486c5073218fc0c0812112460e4c001806d06a6238c16c874f01ba038c16d88091042131c25f80cd0b3a0a8435081ed00810236403808d01ba038c16d8821098e07d425f81ed11d902360c08399100a01b43ff839301da035409882d9027e049c3ab880903ce14f43d98361093a177c0b48301082e0f741ae404991a20894403823d06a6238c312874f0b6e202402480dd01c60b6c16688210736131c45384bf019a012c0af40498ffe012416c4027901602340b74025900620143ff8921004a037407182db10420b044c78249100a01b43ff8803004a037416d898f031a092c402802501ba281c036801d0ffe204400580e310420b3416d8195031a1f9c49a8b171242200c30e8a5713ea2cac3778c130676257c5ea8a3317462d5c54286c5048e08fc1228219130a0e8c453802717ea0a5c09f813d02762a6c4008a41130e0c243f9883307ca0a74218832b06f20bec41b84f316f6283c514837f061a087c10b85cf043a289451e860f180a2b645c88a3b149e17bc41f8a4d14ca1b7c4268a6114f61bc453b8a910e6e2a341be873b0fc21fa43e88b23163e1de45998b611692214c5af885516ea2dc442f8b8717062e6c5cb8ba9174e0e9c2d98bdd17b6218c5f6886717f6302c4798c3b067e0aac47888090e9e14f4371429787461b145038a57100627d43ff8a85130e0a5c498893315322fd41d189851022002c3f38935162e2cac19d895f17aa28cc5ab88011482261c18487f310660f9414e843106560de417d883709e600142de8b7b141e28a41bf830d043e173c10e8a25147a183c41f8c051476293c2f7884d1496299436f8a6114f61bc453b8a910e6e2a341be873b0fc21fa43e88b23163e1de45998b611692214c5af885516ea2dc442f8b8717062e6c5cb8ba9174e0e9c2d98bdd17b6218c5f6886717f6302c4798c3b067e0aac150803d0052010c022867c852f0f9414e8431100e13cc00281f50086173c0f682ab054200f4014424b91a20894403823d12ce249a124c80b0f86229c3af846309320e8429681870c020f9c0ac829c82df201403687ff07260654324892311a2201c4718755044a08f42428353025e0b641cd809707d617f416a81618d860d3c35e862b0775057e35084348097012c0204159843e1b22012c18d10062014036801d0ffe06544908131127620040ac86c5047e09140af8805003a01b409888030ffe24ec0ca89210d8a091c0b08245047e1b1449d813f032a06343fc83e5053a048416c875711c60e4401d82df004a24aa0b0c9930432091411f86c5100224ec09f82d90eae049c404853d0e46231c3b184f30ee20a720afc80b00ae1f0c4178793113a0bd416c87570dd60b7c495815b866204620acc93b027e01b44688225100e08f43fc8926824f201c400813b027a23c416f892b00fe0cd4192854306a20f3c29d888882430bd448f411986360c6201dc801027e202429e87b3128a1152017c4250846206200ec805003a03bc0788820803b06544908805003a00bc40588010f4e201c46886c5074622d2017c01d032a248440281190006063440086490f4e1e94194880710122344118894b0d8a05bc3508289073218ec17a802f0b3a0b2c01d82968233248400e87ff1006187452b86ef18260cec402806d12be2f545198ba316ae2a14595811916f6056c0938121006a037416d80e51532281c4fa88110016066c0c682cb059a208417e8b17003e)))) (q (q (ReplayFast.packedGroup 6 0x12462488ba70b651f6e26389768faf078c14e47d1970e1f2e48483a68f7b147c2f4880a8f6f2cfc3258b408f432cfc42d8b408f3b1edc1d2478f901a0c4443283148c770e8c31d45298a56223c294432986522002051c8990a110276478809d01461a823bcc80314ae1fcc5308a768ee3202c17982a710a21bc204cc7fd12ea02623b7c4d9090a23da02dc2a100b60aa23b0c809088e19a23acc2e112fd1d5e53e87eb14ae29822a0c1ab068619d209bc137106204ba07ac0f301ea1e3a29fc53f0a820a723a8c2bb102d0e36241838c8d47200c1a386a280e301c438e474594da107c537444d889a1ffa38ec04f10251c365cd8c0b17522fec1d38705890a2faa380c80b05e60a82378c80b05e60aa215ec2bd0e62202a135c80904d61b8a0e8c1f9109e07da0e5c80703a220ac0e546ef8b22149236ec80b0e42224438e437986f21ff2368c16d00060a22364c003041a0a2205dc0bb0ffe20042bd84ed0d271e9c28546478f4a1e6a319c8c702d911b6196846c81b32024143881f01b1188e31188048c43188440046238b1e1f72310c4ed0f65059e3138167044e0a72165c2cb01ea200a30ec58d12e5180640680f3076517f606684630549177e1d18418817b02f423e405d80ba0a222d4c5930ae90dce40683210b51026617d83730132261217fc3ff09120e7c17f407f8ebe0fd403f8466806300c415045dd903e223219bc75b0c8e0a4a125c24b0dde25ba125c8090dde2ff4438833711e5079e37781e704962d3c5b08b491319176637789388b9f1bbc47945c78dde1ef22e2c1e710bd0e9612581e70749113e377844e8b67079c2d9459d849220a22ccc2170de115be10b87d08a07092419d8503151d15a610b87e88aa7085c41f432b84920caa031c24900c50cbe19d821704920cbc5bf438384920cec1c1454b867609242818a8885bb092419d82dc80cb092419d806486e7092419d837285f7092419d82fa86f7092419d837b14c5149e0d1883289f31bbc43943238dde0c8a273c6ef104d136637786d0896f092c4314495849621821d3c1e7074d0ea60f38baf075112461258bda890b092c5ee447b8b8a154c4034475819211f2237c28306b205f40f944598ec22012215c807050e0fe42db868c884b038c072828288471fac5208a4a883f153c2a5829c8303060423744098baa0c12202c67d114219fa1fcc65d0cbe0a1a1f4c7c307571e8c4ac43878ffe129c44584a0870b0e8c3af8636821705342cd810a86f30f3c4004377901a13ec3e2878e86eb08c420f436790061f0c231852c86c7201c118854286c3201c5b385eb12b90d7640284fb100a15bc2c888970ad10d562c984be8697201406e8147026d0cde6058c0d0cc22fd45fc4335980605b4602405f900a052402f8614864b0cec12480651022183a0e6c6ef17fa25b443888270da212bc41285a703990c2629388990a490c0e2b6806710410c062c884f912b50b962fb85f9050d0b2e2738800852f1cc415f880a851b15ec40041a3849227d40d1836684972f5412f8bd684931ffc1848800842f24cc49b880683cf24d43fe41cd98ce0dc20d1c32b00c5025e40582a1054a025c4784171827e14f4285416f901a0cfc2cc416d8e8a1d0c14e41279002200c29b81271111056640088030a6e1fdc093c1830a55048640183d70e3e14941cf83f88133266c04c899881db05642b540d98b7219a2046c8d51005020e3e287cb0e49015e0ae8169082d011640183d711b5010612186c507ca248c44e403b900214d422486b2804f1d4400e40258ffe1d3c225846c803b0b94404400b96ae20140368921003a0094013800b01c620841e1804308562002005c195031a1f9c49a8b17100a01b44828a070ffe204400587b513ea2cac19d895f17aa28cc5d18a85025e04c40a58149027e04f44c28a9b100229041d183090f4e1e94194883306560de417d880716ce20245f18a0f14520dfc2f588d1126e289451e860f0d8a28ec5278a4d14ce1fac41a8a9110760df441f87e9109a2c8c2e88b37169a2d845b9885710be218401d875f07d601241f2897b12d616942268473019a11f406c88208077234411f85eb126a2f545d1880b06960d1c4788beb17ba0e9c5d48b9b170e2dec0f581f1054a00fc0648820804f2014036801d004a24143ff818d004e038c16d82cd10420f0c0258043008a201c01d80030c920e4c1cd84c711c60ee425f874f10160334404834712ad00ee402806d0ffe22240c68905032a00ec44486c5048e0e8c4bd808d100e249c1f2829d114213cc10e867c8077089411e83ad031e0e8c046829c804f0634402806d003a009448287b50ffe0654490812f0262052c09e8801004e192401d84c7032a0e8c324839307760d4c47182d90e9e0bd4404891f0c7618f425b84b9044a101420480cd0346120c11688e100fe1fd201dc80711a21b1411f8923123e23a4279880b05ea20241a388f103020aaa013c19502920e8c400813f031a1ffc0368041032a05241d187ff068e03b41a381950746200409e813f029606343ff806d02420d1c0a483a30ffe1b1411f8987004e015c3ff814907461b144c3813d0296063416c8757024e1ffc26189490106120c01d412787ca0a7427988e30b9e0e4415588f1007504864688225045a08f4043833711020f0c47889271042130c48a80c9035e) (q (ReplayFast.packedGroup 6 0x4bc026813090bf201416584e510be04ba490c14900ee04ba21cc45d08710ece0dc83b2923b1ffc2618445094d23ce2e18678916f053409b40a390021ec422580a2902b01dc45b40598f6201622ddc5bb102921f608b8288841b2e3c1068b90908f06441f246c9971e2e4410886c9126120962e1868c8e73087c25b415782ae05a425c418f875a063c14e4735908e0a72372c333023119065c7820b172118a639a8739103117661d186e4896f18f443e8640842f1e7410b83a58bd62d921b5c8250b4d0cee18d831f102d0af63148956849718a42b4824b0bb20af2124c62911e6247210bc8f31242260c25b83a5042e0cec124836b17492686314824a839b18a40e641e791e618a40f3432593062484192499f8c5217622e7c6290b9d1cee479873a8a0724844c1850290a723cc42945d191e61742197c8f31242260c25b832e870724844c183828a9724844c1854a85bb24844c182dc80cb248403242fb92420bea307c9830c1d0dee4c1892106f5149e4c185268347260c0d18a3f14a912be31484ae8b4f18a42d3499d91e62d7a4cbc983147926564c18a3a932723cc5b048478b9a227443e863c8a8b203418d83310e490fbe2a283ef08e10c464068725108e0c42477c53511dd2636275886293170d1c47c462f868a18ba2f9c5f30add1e8640687a510650a3e145828f03911d5e3d08b2a8c5318a43ab880b189e1f2462846298c52200a3abcc4f069231420f2ca670ead074e0f281d2822f14ec08b8802930728c41658a328847200c52c8a650845260640681b9068621b24bfc80d03620dca436c80d10da0c3a36ec3a30db925f63828bfa8dbf1b7c2cc41ad80a206b401f41bf850601a40df83c292c3173431e495f94da045453746dd90161b14121875f0b9a1b74114863881330264490c95f00de258246dca4d14c22482165c2cb11b620124bbc3a7166d25ce190825906e6211c392496f846225b6030822492cb01440f9486d90da0c4a275c4e909d60a1a4b1c2c1050d257606d80df0385256e2b78a77151925662488be68bfb1a842fe456f896e15ba2ccc4b70b310df625b837c907712dc41d430d896e0c320bfc17f09e519ee40387a70d1915ce35180ef1005107e1bc857309ea2002178c2f10cf504364ac841f0a6a04324acc29d083e14dc086495797e6202c2b48bfb049621c45f385cf17c61984605494f900a051c097494b9006166c23183d70611251622e86b0805707f401581f2927320343d386570f2524de34e8b7a922329ec3ab87f3122124d640087630a21125e1a1833f092e200a499c2111262000c350492d901a13ec3ea87bf0f2924a61f285970726238a228c39b08a120c620f8800869720141a588311209248e49688008a9b0e8c2c9854c8c9f2cfc3278b40924329e452085ee857b2f845f34297852e0af23ebc8fd0fae1292469c59b11a5247625b8bf31016178453b8a8d0ade2c7c5998b4916be2dbc5c18b97092215a45fd88710bde1b7c2cc87370e761dcc3ce8be917f2303426c8323095e24742d3880f089e301c604866117c61ee248fc93b1005245e253891590f21292226c44d1001142e40083cb09ea142a2bcc5790afe2062368c39b098e12e215ec2bd0da100f601e82aa9213130c25149038166033c23f844108ba23b247cc80b01961c02278c4f109ea0a1a328cb3f0ca22d0247bc461087112de54d85851531018e25b80631086283a031c0631451210e50d8a1d1086281a479cb57037a2d52476c81f122523a6404844b0b86228e37188af0cd1109e213842d053913be26f84ed09de200c4068341036216b2206c80b06821032373c8090dce228c37448db89de200246ac3fd07fe0a1a464c0dd0271230e40087a709ca2222460c14d074612e22f6c8050bda10da45bc903100920e61d18838916b05340a3852a914f1244450cb9717321a745bd877290931ffc2618447094920e62cd82e8906b20e441a8a6d14de299452c884914ad226e329830e913320243d28668912b20043d288c6912303cc02f47e1811223220b0c39902c1171644d8800890b171424243a98752121224ac3a9092915be3f0856e896f018c5154485890a12da2b4c48517d90e3e2b48217071e2ca2414c56916490e9e2b48b2280f72eac1d3407980f201ea2eec5eb100e24c426984d10d0516163ff8585100114f606885dc806f0b7c4144031806e0b34018413f827e14f425244098bee1022445c13f0a7a127a1f4c3e910192206494880290e7090c48f48658486248a347c3490d1d218e4618804903713b440684ef09be2302331c66310351d4627583cb10451b1e40583410d8d0e361c8838c8e13300c60287090ea104de09b8804880b1014403486181e201e40dd83c286030c0440143d589d210fc2438438878f13ac1ea83c710450e2e2ce838a8f9b1f343fe43af875e200a184c3091005217e0a4880290b701dc11248518f4e1e52427c7c50f2920fe1338269050520ce2768790905710fc28543ab901a195c3e083aa905320243ff844b0ea61152413cba9074d12d61d184b48fef11743f6407b80f60a0a3f8c65710191fb6221843888a3131c25d43af82920eba21dc45108751fae0a6843684c703cc08242618d4a098c130828281472004051850a8fd320042c2844b014605c2037c06f0ff91f962e284948fbf198440545b3972e) (ReplayFast.packedGroup 6 0x20b2500c6cb101515fe2e88854857715fc15d47ab87961eaa475c14311d527fe44f88fc93fb0f3441644c18fb613024fdc09906451e8e26384a28ec31e9c1e041678b861e8c24c81670722207c3b049f98af2129a223c699088d27ce3728758909f1ec44274139925604e2252c801088a12940ee8510932b11144eb48e9901221463a7844b08a9213e404874f11d1107620e8887082d1106404874f08821b5422a482b901a13ec427479f90161bc606586f085771adc3cf42b985760ae440b44478d2a07141c984468ff7203427688508f3f1f4c3cf87fa8c572d944ca44e989d220aa1cac4df0b220e520b5c0df02d5135e26b836e817f02fc08844dd98261362223c62b09410e9619e881686470e2c40889c285ef164417b407b96f60e943f1849100f60c8a168c80901fe042422387d70dc505ae06d828282d31374315816902d60dbc168486589da15ec1fd48458c9221922f0ca4114961784400464f8db210221fdc3fb110e15c229fcb2b109a211459f8b410c9e2cdc32683a70a7e27c653b837c93970e9c4e5445385162f8a0f3cb3703cd10f6229843d11d9079e5bd81e693df0f8c2954877845a08fc112473b949612f2333cb4d10a5187e336866716ca2e44125432f8dbe1fcc4004217865e085a0f3cb170fce2c7c5a6885303cd12f65958a5710062c5c43b44998b86187a1b3cb2b0fce1cea124cb2b0fce213459b8b4d10a621543f2824881db200c40587c308c612641b384bd030e03b2466c22d11e11de6525877889a70714269836e8ad7091c030822481db15ac07688cd053925e652b8979100527b63e9857d0ae11c364338b6f0b9e2e24386463d87ca18f24f5c3290f4e0c42124c7c9049127a6324829302a618924f3c821117e0f0a4f2c3dd0829237636088dc8e431ec44b945f38bae1b041c245038be61c8428149e387ca1cd238bc3790e2d25ce1e6897293c31bdc4b5840493bf066c039882093bb0f9444e839907d5276e5cb807a93b320a459b463d873618f2489c3e512020e6c149488583ba0a72246c48d122514be442852e933f17443e4899e93af137c47785108bc317841c449d581ee07ea4e9c0f903f520b626f88ef0a290e061c0882c93a3201426f858f072925961a1896482af055c14e49cf8ef226b2267c99b084e2662266c4cd099e20624e6c2fb06fd272e59b89b9969a1f224cac9ad1329264e0dc8992932f070c19c4995963e092e59b8b4d10a6215412540a79336029c4cc4993867e0c3a4c5c72f101e193c39b87450dbd092e59987c90e5e2e1c1254979900229043f989b892df2e245cd4903830218b2168c76b05a123066018297180922861cb84b89077034c27e8902871f20ec1c7430d861a0e3a2a9c83b0aa512be1868552870312bc1c048539326214a44dc99316e91f264c98b7280c7018c4cb437d95260df21a6ca2713290d261a4880b0f920d3440143cf9002204c0fa83cf12f2201a0dfc941037d224644d880c904b2094403485f89da217a261c4c30ffd195645088068b7719542dd46cf9316202a29ec8911009144e0a388c089ef02d429e44e18d9e138221dc47f087510d621a880a85ff17e417f446189ee1b3c2308512874b0e941b048c58462231246cc1b112dd00164cd8999000a0292377c1af11b118a63148c048b33200c1f186ee80b30164400454b8a9616624e4ca831359267640187c70b1e26724e3c1b90e711f2e53b85f28adf2e243e543898712236a281c5030add26ae190878e933f21545c387e51736209c5f9880b10122f8433089aa91eb219c47a460f8c1e1782191c70517ce2fec5fc8c0b180e1364191499d88c60c22407cb4b1339169e382899e87131c8453b43718506250423a43238646113c257880f0712169c1b849b386520c84346475187ba1d422dec5bd0c861892441c82f11660a7243ec7a710190256441809490ef1f9c4d9486d901a06e443647218fe62962002c005084d08a640585cd04521c8208ac11510f900e640681b9130221dc07c803892db2034079886c8e73091c4b645498ad22fea270c4e10a91116e2ea838485372ccc3974299848e116a105cb8f1722082c107881683cf2cac3f381e6845308a439c40a18142027202ec29b05320ad402e424b97362dbc4138b83075216cc12549c595220df24e1ca25132907060e0845a92cb07044b2472f9692267238ec37f0c1d116e02781f28593116c39784490a6a0b22039c0730e3926c65a6885513261f945b98867170e26c24e0c60f149912d62c984b4937f183c2f74401848e01dc20049bd901e169a4ddcb21166526e62f786de936f2e0c4dacb49133a2dba412c7a3104909265c387cb049126ce5bd8a6512222a441be83a714c229dc4258b37151a2d342b78993163e214c0f3cb3303cd26c638685ce935f2e0c2d949ad951a15ba0fec60f149a298202ec1fd005601724d5c8670e0a23d647a85ce93530714480829d07ca22942de85f4934f163c4c748a18b861e8c0c844c38986111c25147ed873612e21d2cb71170622841d28b968a9311843f6420191aa0a1c1cf820087df15241f747af8af620023d6c7af0f5a20624d2c3df0ea1268e46a81848e771cdc39d49838372002a271c4e109c60a1a4b9c69b080917062e086ec906720343d3883292af20340d889728f5720043d887aa822f29b408b8a6e809b))) (q (q (ReplayFast.packedGroup 6 0x1cb41c984d4801b0634027898505f6167403181a303662a1432b8b7b1746197458b874f0b861ff40ca800d16560b2c3c684e509e21f9c61d880314b20e444fa834b09aa0c8c38e8a5111b620d42118c1306fa26b425783a7163e213430f400d833606cc402800d084a1d3c32e865f08961e9403b880500da1e941e681710bda259c401407780ee197c32e88e7100a01b43a785ed0b0a05c44a484290cd626242fd4077900620ec14382e507221264471866b0b8900360de81b3100a01b42e1874f009e202c32e865f08961e940068077073e0e442fc84d511c60f842ae866b0c86239c26188ff12ce200c1a3894100a214344c38831021501de0d9880500da170c3a7880b0cba197c22587a507f2207c22086ed04a20adc200866b02e201da200c7a5101606cc402806d07f2197c40f844104a210ec2e1874f08961bb415b865d0bf624a41e6817100ef239c3fb840f100603342f682cd0869013e0d988051016195c32e81bd0cbe091c2008077044a17ec0ce819b046e1d3c2e183e114121ff41c8837507f2207c27882c30506013c0168681087626220d9c65f0cba227c2bd84ed091a0fec3e987d5032a296c405844b0f4a1e843a785c305fe115437688ed04a20adc06681b3086a1dc417a859307461bf4368861d053a1d0410f88190d7a119a246c1bd0ffa065452d865f0cba227c276880b08961e94036818d0e9e170c17f84550dda0fe44768251056e03340d984350ee20bd42c987f707461b444018347091a0604233855d0bf61e844c44a5b8cbe0bfc40f47a1889615ec3d284ed118d0ee640686cb0f410a263f987451006000c4af8288872f0e5c26383b894ab20bc459860b0e69294e1d186c10b360f8c20b4a4985fa0c62523c0f30ef32004520877886bf04f41af40a1840a000c0504a45804e0bd416c47918f22203251fc81f0f41023604683e494770d243e2830e8f23207c3d28790920302344804a338ec614b2517c74f113127ce4f9880c85f30bac17c8816945719241f544c188c613024f9c2650336067417e883c927f192449f498b836228ca0bfc18102fd057e405825102bd222e36084f2811719f41bc808a8f571ff40478091065a222a182c2e50609173e5b78b8910ba1f9443387ab0b9d226644c88088c9b1cbc4c5864d167d27b624885eb172d275e4028941069527563ff889f093d274e2c78608934b0bcc13282d890670e8c3af83f480131d7400443a590ee1ff2004c6c300110d96122836486630cc41d246f9901a0fe44194325864a1ffa267c10301fe133a379c6f90de6119a47bc3e507d522ee12c826510161ffc4278800873b0a1c1ce88ba833f1b140cf846690d7018c4fa832a89b721ac4f94447888e1ffa0b3c16710110c5618a880c82d3136c0b445038a06200204ec4fd01390dee51d880485bb0b741bd40b3816623da4c9c2dd145d129625287fe85a30b443ff463d81ae18f2310c9d710010a36146862092db25b4404488d8d9a2232432c865100925ce4e9880c920b275440648ad92e6201a41ec99310191c864f688048b571c84403430f901a16ac1874791901a1e5c45687908a5314a440145db8bb62032297c8030a5e14b215dc75505750fee1fd88048c9f1974327456d8cb226922aec2370ad902860508b8e86470c8c3ff453b90160994363450f830a25ec2a8855d0a1d044629d81108b4f20245f185a68ed320144a089048dd710fc51541d39002202422484f1103e074c37346b185b209ee13d84348d4300fc403451790121b2c3d286ea854f0d243b4421590160aac41e82a681432e441088214813b20043d286b10886145c359409b813a028404d86a0947b1ffc400844b09ca161439188fd11dd28ee0a48941025d22c623d81ce86ef0ddc4064071808601c2415c80908961e941114377905622c41bb4a39903e203251bc4ed0f4a1e4a51ac80109da2004225857b112918861bc862092db112c3d286e88c7320340dc896c844f087411386388f57302c5fd8705104e17ac5cd47538f56200200ec753003928ce19487a5062128c64e188110ffd1c7650387ff13ea204438e403d807a0a82438c1810bae07da3eec80509da1f7203dcb7b0fc6209c5fa880b17c61c145fd880910e2147c03d4a2f86f626b2516c801145715ec3494a2997321242323c4ed0c8d1a4e34988008f671ecc4004899889622623d9c4ed0af61eca513c8030b220c22512c7a91015123615280cd091901a62c2857b12a601a44024a23918e074c14e491190021ec4285881e887b292c2118a671221041e0668463020d0e26059843c86f702642ce8a0f138629341bd83891001099e1348267117d282e405817d04ce1b3a48ac1bd00c208cc50544d99816136448a4a218ffe12040554a1f90061644440418986f2010c2024183830606242024a1d85e6099416c4a1b85ca16ea0f3cb2b1052079a50cc1a70e71140e1c18502942f29642a546298c52300a50ac25f04b21e4a4fcc25105e60b621b3cb1706cd2456273836b070115e63ff8523090227e42bc891493f31ffc240852313f108de11b87fc911b17544464a1390221ffa40ec2cb129e207440141f983f21b1431b4a118bae1b0431b4a0d90021e942864a0b848e08921c3c393070d213e427880894131d3c24c4a05913e219218ac80b0d8e0d0413b831491ef0f9c47b4a03888a) (ReplayFast.packedGroup 6 0x10e6143843f0871005e40684e5001a0fa2009c017001e004c40686530fed18ae13283188bff1cbc40787570e6d0dde406866506ed16360cd8821117e010c1e1458b846e0c0c3fe44db8f8228da265c5fb032a120a246c7ff089a1ebc253447188e2128a104c5bf0bea1ab4104880689070f941f5875f0736227223acbe117ce2682235c1810baa1b3a039c015002601ca229c5fb032a17ca228c6d1111e1142217c7ff016a02c43a7839113a9108622e840e877f0424418437f971e1aa45c8430f84ca0c3a1a8c70509190ce63e289ee8647281c4088174860f10f44e242d5948210f2169c87506710ab617382ef102d05f6179883f02fa0ab214ac6cb0c8d01c60d5828305fa01c213dc84110961d5c59b424b948210f211ac75f107108ce04c837e842b0f8c360842084170a9c01d41a9833606740d441e38bf623da0dbc3a7109a2cdc2e889b083530bf44e488750ef105d650789c282e723544f28286823b27141be8a47150502f612b80bc8117201c30386b90115046e0218812823306a40f185fe82170bd417984810971030e4518808815b08d4466403f87461b0c3b2846680732054405834704a21ce4112824511e2030c056820b0de2261417d83a3033a066c01c803f0ffe164c16a819507461b142fd810110160d1c128810b05ea1d941548215019a03240f4817f06aa208432285230fa60aec40086a110c9042e1258636807f167403181a3140e283c5188a51106a1b140ca818d0fce2cac58b819d033617ec080880b068e09444028a85128212bc38e8119109a293461d81e5138a0e9c0858195031a1f9c5958ba3162e202c1a382f50552085460980c903d207ac4108b7b007e1784315410b8c6e060410a82cd128622dc21740c390160914478819507461b140c6819d033600e42fd8101102a0d1c12888170eb20b4c15782e7030205dc0f4817f055218dc32586450c92190c06680cb0192030c3b28307104220040db835b06aa05342c688050b162504430803f0ffe012c085861506f220c408d8585023a14240ba844d089605cc14a41b789961ffa080c8151016208c40282db0bda04ec09e81b70466040417382ef10ee205c4058823100a0b6c3ff81b70466040417982f504a220542fd819b033a08944a086c5026e0e8c454814d0497250c239410193ea0cac03181a3100a20542f68a41149e20d44058251032a2cac609813d02762a141a3851f17ea0efc16c8b17033606743f384af174621dc39c82250ed225044268985048a04dc17d875911e2136c191871d0fb20aa461d843d0bc207540f58101138a26b40f3845306a108ce0db8823100a205416d85ed027a04ec542880b04a208cc118822d010e2c5c5b2886104f6202c1d189f501320c8c52082f30e3a17844d68b1f10160bbc173820b04a206543f38b2b0656018c5278099064610f44e283a7034620d4257884d102e0bd460983470bf6066c0ce88211746250406481190fea30ec31b824b0d822dea13dc2d9033606744108941019209ec23a41b790160d1c41188050c72205416d85ed1002069c40387a7036e06ec4fa832b00c6068c5208a4f106a09443ff8195165604f409d8585090611fc4088a85033a1da4141894106f6281c0648475026e2614507844d02960e8c17d89c30a161c7421e82870bf617844e289ad071e20a459b88410d62069c5b281b91876202c0ca8b2b18260bd4173820b031a2c5c5d187e7163e092c5bd86c108d5208e24087fe903311dc34885d310460a1a40ac80100d601b440288150b2601bc27688630ffd205640582510fee066a304c8050b2618223fbc80d10ea0eca3d0c81510090c5e406833f04a60c5a184c59b07c60c223cbca6514f5167e2c6859f10310a6e59587e7053505be40681ab02dd1d7644f88ec8c9b2c5c1d38be116561f9c59b884d0c9911be351846e836706cc406473186920d0c3cb472b87662032394c39914551bfe14e88ef07b614c234fc8030b220f8c34f430f901a0d0418746f7900213b435946a5932e2032340c5bf053912a622584a88a072904281464d969a267a30fc95f0009184e4d5880c8c23184c308849e8bf30c841e840bd817202f22e2c32103560d0c18c44fb900613ec2cc44e980da1ff226bc4e910010fde1fb84d68b5b1d3c371454d8ffe15ec01241af900215ec3a941578a9a055a0d2c1a5035d160e39886e6835f06bc35945818c7e0fac481450d819a1dc221cc8e70871136622589d4822f045c36f44d596661cbc3268b40851326b453b8117822e0a2224cca051009124e12882d8891b2fec43484d888e3225c24e42af90160b9c157821488031b1411242f78d820bda1e8c33f07a106ce19f85ac830f14b40c3852482430e8c37b407783621a9202cc06d0ff9013e0638434801b1ff43a7800d0d961e9422585c30dda016411b865d046608c4027867909aa0e441c984f10e5a06645064059801a1b2c0de844b0f4a06343a785c30dda1ca439580590b0a15ec2c18581100a1ff403681950e7208942fd819d03361b141f0872d03660654402806d0cba197c35a876b0b4201dc06e8769103a10dc0a68120836713543b38391092611c41fc84e100ee1da4401405980b20e440124059831a00343a786cb0f4a112c2e186ed009e19741fc84f100b101de3ae83a3070a167c37f8472809f170c3a783cd0cd6)) (q (ReplayFast.packedGroup 6 0xf9c41a80ad01d913061c583e7106a108c07644b7969e1f2224ccb4f1135125e5a7885288ff2d3444d427b905209ea238c82916710e9e1d3827a86fb29e41be445f94f226b221cc86b149d10864358a50834721ac0d1406380c6293a1f3c06314a10e2e03181a2864b0c942f7409981320e2a1dfc0990b390bee17d838a82b71d3c0ad43bd890213020bec1a70b19005600a817c85bb0b7428143b792d6143a169c2d310190ece2718438860b034c18243af931a20121cec8d507390e2627e8388874b140435843838d42201a198c47f08410cbe4018053075d0c1e1d9880c85f306ac2fc42e9945e2022157c06f07490aa651b880c845b035431e4073837601ca0cfc2f5033d08a62fb888c830b035c1df4157830a055a100c61b0c32127a0adc44b0e5a170c3d886ec828b12043ed84a8825b1ffc2bd84d881cf20d407340ed938a0c32073c307061902ce17d859c815b200c52b87f30f2d024e26f80cf090e10fc059407d80c6068c528883480f711c43ff404d8e620d1c50040378916164c419401d806e007403687fc803b01ec01b801d05861ffc3c481bd00fa08942208259033a066c41082fd02b611fc02682cd1002103c21085a30ffa033424b8803076e202c15487b5029602b2026c04d025e04c404980e70296200c210880081cf039c11687fc81cf09643ac881705b20b9c40585a3100102060ad873680fb00743ff847f0d8a01ec01b801d0ffe1e043c4878d0f0e06f404080fd1002003421f840f0ffa2024066849708be0964405807d05ae0ef438b85850bf604c416686db05420fbc0bf4081803a0b0c410407b831a1ffc00e878d0d6219ac03d85fa80fb03f41e1845d100500de3ff87870cbe197401b407b8cbe19743ff889f0f121e3440086b1081e15ec1e6866f0dde1da201bc499100100761fc87ff0cbe1974172839104021ff41fc865f032a0b94339812d028a01f43ff83910fce0a7c59589f50656018c0d187810f121e343c38ba30cae2dec455865d037a063445d8877162e0be41918a51106a0074071803701fa208201bc081100229043388585024a003416b843d16ca2474542880917c6154c4e2815b109a0e9c2e88b37169a1f245c3885d0fca00dc4048125150a1ffc40082d70b0a290440889f506560c8c5038b170fce304c59586c5048e09144c2892b0db60bec4ba871d0bc226b458f8b330e5e03b403d82291002039c3ff80ab0746166c4c842298d5213cc0c082ae80f729642f7854b06ce01ec24183eb079a08a2076cc1301d900de112819b1042021c4ef80368103007407187ff05f2195c0c681bd07f2197c0ca82e50ce601f443b812d028a0e443f3829f0f021e243c68787174622ac32e88010ce2003416b8b6501022cac58b89f50656018c0d187ff0646294441a8a41087a154c42685d117c620246098b7b0d8a091c4c288d505f62a1430a871d138a05342f083a7130e26b459b821b163e2d343af8b330f92202c3978b87067e18ac3f1885d063e125403d836712f21ed401c8218810308943bc819b104216f401b89df06f22224040867b0a790806402889f040109261c1832e84530fbc44440819002200c4b3876311de1f6c20383ba806f1f9c5958b1713ea0cac03181a30ffe0c8c5288835148210f42a9884d0ba22f8c0718a0718262dec4c288d50db60bec4ba8a850e3a27142f083a7135a2cdc58f8b4d16661f243978b870fc6217424a80ed148220044088965037e06041bc8081111226641f78383096e0cbc3af803681db200c4bc86a9006f0d9c03d401d85f20fe432f82e50ce601f409681450ffe0e4432e8037037a01f443b88bb031a161409d813d1002247400e80fd01f6208201bc03701fa03ec4104037840204c200ecb1713ea0cac03181a30ffe0c8c5288835148210f42a98801001a2f8c4048a4b00fa304c0ca87810f121e345d1865716f622ac0de866d02b62d9400e82f5055a202c1f38a85025e27140a683a701da1b441748149126229644c2822905f61d1438e8248803b200416c801d006e1d644718331048a1abc1f2814d0296049a17cc1bd07f2197c339807d10ee22ec3ff829f0f12197406e87af027604f4400800d1012066c17e815b05f20b6401b875911d60cc41b247af828a01f41c882e5053e066c17e8201026919ce1c687fe8ce319c4400866d145e2022336c8ab0f1a19cc44488010cda19c42fd818d0a821d9c3b188028b4f2f8c42b87e50fa2169a282c9170ffd041645c810481771ebc22680bb0dee2004282851090631d7c368835705390cbe1978a16894f20043ff857b088a14440ee84a6904706541f3480f837222e42c643e780de1ff43e088d508be0ff41ff83e70ffe0f5440047c18bee193c22d88070d8a0dd23bcc23704491da61f287668e6f0be43ac82d88de3091c1ba46b98d72271c3fe44c18ebe163c26046eb84622862366c64f050d19d6403867510111ac637588008d53037407382348d431ec4479467b85fe1ffa121c24306e9192e274806f091d0a463ff87db090215ec055829d072610a4250844d004e0a42323cb7b06c10c3e187880c87a306e41e8461f900613cc2c78a328b770de4021867b1001152e36f854b1246187a219c17b0865102636685bb04261022184c3091005028e40083cd0145191640184df0b2220ba31bc349067e1e4a249c2f30925) (ReplayFast.packedGroup 6 0x603581b9003e0ca41858321063e200440387fd003a16dc01083a30ffe008c40385b7000205342c9859b026e2014401848b084a01643da85bb046e21dc01c4023804627841e681910cfa15740cc88151186200a011c7ff0ffa2004011806d00de071a011c7ff0746063400f8321100e16dc00e87fd10020c2c19480e900d6202c19f81b90bee099400080330ffe16dc2fb80010302172401187db1016040425f80290971008e40184e500461ffc2a08805131e24ec16d813080470f9414e876707c2157424d8023148a06740258031050500ce2d7803f0efe1e2c3c282d70fba00ac1f283ef088a233c288871709161682015c7670aba13ca014c2f50541008e40583e5053a0bc400189068043063400f8321100e16dc00e87fd10020c2c19485f700021ae44d9819106f201cc03087ff0ece0f942a08805084a178442f891f0261007e035880b067e06e4132800107a20b2c0ac8803033a2924400801f0efa188c3ff401f803e091c0ac8803037201ac405833f000209940ce8a49100a163c1e88801059617dc01087ff0fba008c3c28787052216ba011c803100a163c40087dd0eea049a010c80110060b2c40582650302174c2e481c103e6208402a80330a520a8415288ef0006017200fc159100606e4035880b067e0004132819d149220142c783d110020b2c0c685f70046201c00e85b7003e0084035880b07a220040ac880303720cfc0008265033a2924165877d0c461ffa010c045119e0f9401085c900521b043628803030217240f9802b053a015400185fd144d00a614e863b148a0f843ff40218b5e1e1431187fe803f01ac40583d11002008c403801d031a1ff40ac880303720cfc0008265033a2924402858f059603a42fb80d105b60b3401a8721104222fc010801f03ba1dfc18281810d1e0aac01e86c504320acc01441dd900e1e9c2db88030b1e17dc02288cf07ca07742c587670ffd0776401858f119e011440385b7074617dc405821b02fe13cc3ad87650542174c2e480cd03ee0a741aa852d0c62134429c876b0c0d008e1d18159100606e4035880b067e0004132819d149220142c783d110020b2c2fb81dd05b60b3401a88210ffa008400f802304620dd4200822905660ad4014871f119e0f940bf84f30ba6172448d81f6845306e4035880b067e0004132819d149220141e8880102b20b2c2fb80d1055610d40c081d5019a150c30f801d0efe0c120eec159037201ac405833f000209940ce8a4907a20b2c0c68803100a163c40085f70ffe15043ee81c70eea1e143be878700de1ff4093860b06ea0a4443985af148a17240ee4029900a0cfc3e282290b0a0c6c0bf8028863715f42bb85e283bb0f8414e415980d6202c0dc8265020903ae1db83e481d306e4035880b04ca0bcc235806b10160bcc132818d0ffe0cfc0dc85f701a2056418583210636200440387fd09ca00742db80e903020c143c281dd01ba01644fc82df04ee1dc40758365119204dc495858f055e15d2074c80b0e0218b4074827713f1056640581b90be6202c13287ff000206e419f85f9100a12042c783d1059617dc40085030af615043ba87850efa1e1c0ac864b07ca0a442d78767030217243bc8701053a21cc0748a4507c111ae40186c7020a200c400826508d61ffc068830b064209dc40387fd134a0074182834b01ba164c3c287dc852311ec2dc85b1052117e6132819d1491077640582f304ca1ffc190880710020ca440281dd0bf21ffc0dc896707ca1d9c1ae806f0aba0e8c31f45f990061b1c13b886505b626922f9c265020907763ff8801088a15ec37b81dd090214122a0c5410ffd17be24089a68bc31ffc0798425124220042a0c57b144113fe01389f8801f003c43a80b684c32c8439342298efa1e0c1fd4213829a1644097406b80d620142c988231002071c3ff406b80d6084c07d80fd1041084e2ea8229003a084c0de8807070a1b1446887fc845306e432782290ce901ae19f875f0baa02d427f806b101222e42a0864f100d071e40284ed10c501ae2ea875f016a13fc36c85b90c9e08a440381c70f0e1ddc3c6804d10021ff43e0806b1172019c13082e90ffd177e1908a488b8316e433141578746055c2ef44d9940e136225bc9b9096e16f63ab8b32897f033406587db097d16862c2857b026116760a68593025d163640683430c7114f6079854089172184212434d8916251204cc09913860d34421823288bf290422f8800876f164c1d183b68a4b060431f445f92b6117c3f98a59137d143e19487a50625140e26f86228a031294463829d0e5a170227ec9f505f5138e4fa832489a7200c4008a410fe61cea154c74f125d082640387b10cf903de34c84cd09a500b6365802d13e62012016c19d0d96097c0cd82a90fee200c406883d059620040dc81950bf603dc02a870f0e221c2c38388af045a187c3d486c511de1d8c104802c81f31ffc3a780f8855306542fd85f2852b1a9c3ed426d87ce108a096c233137d03e61c8812c81ef1b2c12f883d0e221c2c1658295100a09b4365880d01ee03e4410419f8746067a14ac2cb0d962034388870b01e6200c2cd852484db200c2c7852484ab0d241a082a8849f286c143424d8faa0954127824d04da168414a42fb85f6270c1a68843139913660598a0f069a0c8c4fb89cc81cf149c07340ed8716))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec276882313a50056049857705fe1b32008c809019600445058015005a160a02ac11d101a01540dc890512e6208208ec18d101a06e458b880309be1fcc52b80550ffe15ec3fe8a8316f604c41948a410a4e20dc257811d100e2d9c2f5816f10122f84225803b118e19445d1819500c22cac4c2884d016617440318855015a1f944e2897713722e1c5cd88271826092c14d8b1f139e292c4fa82fa823b2a0c58b88030fe6295c40680551482149c41b84af02620ca40d984df0ffe15ec61e81950ff20a643ff819516562a0c58b88030fe6295c4068055067e09945208527106e12bc1428131065215ec26f87f90ca221341f282f3187a2dec28f816f16ca17442c88ba304c626140598063015a27144bb89b9170e216460989f505f6292c4e78b1f05360a2c5b7882717060af45f18273050204741d182d90bf6036c2c58580857b0bec52580b300c62c5c52b8527106e12bc40187e5097a2fd438289a117ce12445cb8b8f172224c4356839907790a664048be1109e112c3a785c317ea0efc0318c13174611d44c2848111fa27d419a82fb09a5098e0ca83e5067e1ae42fd819b1252249c27f839902d621fc14c84110a4904763a785fb125101560c6880b0ffe20343fe8055023a213c4038013101d04762a78055962e30f43fe8a8316f6200c52b87f313ea0cac1c58837095e01544038b670bd60654609826300aa201c2f58b7b16ce2a0c58b88030fe6295c4fa832b071620dc25781950fce2cac42685d110aa1ff44068c1304b2184c5d18061130a0bec08e897713722e1c5cd88270752092c2d6829a84c72e8c030864d130a271417d83e7015901564fa80990bf62a0c4fa832b07ce02b44e2805516ca1ffc4058803032a304c5d182ff0c8a2c5c3f98a57071620dc2578c3d04c6273c5208a4a84c72dec3f38b2b109a174458b897713722e1c42c880b109e15ec58f829b16660a2c5b782c7104e2e0c5f183a9057a1d3c3d885c3092216641f08b970796098c49840558bf62c5c3ff8195165627d4195880d10061fcc405884f04b2137c30987fd00c2261417d811d12ee304c5418a57071620dc25787e7109a0bfc322857b00aa274a2d6cb1f035116663a7889307c2056a02ac06f17462034405884f04b22c5c5f98c3d0c260dd40d48845163e11c43de8be300a9161e58f829a8a9f203445c8980857f300c602894d057e0012030c0610de101563f3829b16f6199c23f828b170e209c42c8054891320243a7848709120362171c2e309250b1e40587e5058e1f9c397428b96f6153a139c28b04e61c922a7c7e309322e1a266cb7b10b221545c385eb16ca07da24cc47f0b7a12621bfc6e106fe1332144c84f100d069652c8b2b0fce2c5c1c58063106a12bc4268b7b087a292c0d289c514c22e3c5c881e70d5a0a2218dc0650635135652c8b2b16f601744df8b1f09aa2ccc24c8b870fc506165368a6f030a153c4f14117822e0d9a2bec3e512c20a72163cbf316f62dbc3f18b83104e1c1415e88f50922300c6028b970e7a0b1c36444cd899a177225bc24710b50a162bd80d70212265213acb2b13b212da0fcc87103f1095e13a8284809f202c12b804e8aef197c3a841cd904e1c140e6836112b10616537818514d915d60ed80668a97201c118828d06c612fa033c37500ce208226dc74f10160aa422a82b704a21e7a1bec80d0d96136a0bdc6cb0e9e1ecc51a817b0e5a0df2296c80b13f2094413e879e897f0a3445882e8897320343328790896f1f9c4dc428f851e27e2254c7a509da1d442e1881f05d218dc12889f904fa1dc431680cd03020f4c1828286893b27c43e581e686ef203427683770f2100f6403801710160bcc2e1880d001a112c2bd87a509da043c01e819b033a0b6416083cb0506082441680c704561dc413e802288e31ec42bd844b035e231c238449b90061fcc52b89c114c21f2c52089be88eb0b2c35c85fb126a189a125cc3d100e191c2488569057a05bc23a411d87ce092c08e44958ba207dc42b87e50e19122e34f890088ef25d411987fd137e152a238c89302b511ae0c68366889f15ec3a7844b044511262bd874f09510fce19480c30076231c340433386660c62003c5770b0e14cc00343d1922211521dbc3cb076e1a5c41643b78796196420242238dce088c511426381ae0424501425384a6098a1c3cb330521064e0c9851486ab2034365835486fb1bb42df85b9022a1d721aac47709b50d4640187c314a90c6e307845e861717fc5b7420390061f1c45941b789da203202eca5900b9069613684c1138a06da08ac1a5118e0a7205fc20307e6045405f42b383821fcc4f841c193820702152c80d04ca1a92131c1b10642098a148c72f0931012e40386570095070652c8a6103820df2114ca1308bd07de58f81f680bb270402e415d9382183a0a9c15d02a6127210dc1c10f95086619f82530e4907de23884b683e722e42e241dd9482292a0e0ca41137d06464038b670b9d0566132865a8263203419f82650e49049e22486e6820326f4609844e81a317dc2e0407b8dae00743cd405d94c2117a02cc7ff0e9e21243ed83870539015624a835080971d84403403d947e203201cc80b05e6057a01ac0ad148610f2019c321062100c62cc84fb059625fa014c7ff0fb60a741c9807a804716b440440218af60bfc00fc4d7050d) (q (ReplayFast.packedGroup 6 0x13a406288070f4e193c3ff857b05fe03a4010802d01e203bc41040e981d204760ce882106b20472074c2c3016e11340e540c5805a13a43fe8021028e065405784ed035a0dd437587ff0d8a15ec00485fb033a066c41088451282031405b844d034a16a42ad841b01d1072e3d3864f0a160a1a0d2c3f10b4a01d408684b30212040c4ee40e99442120a020c2e1064e08ec1af4021805a01040108b67100e13a45bd87fd1012202c0cd819d020a30ec52b88030fe61bc44c280b3071620dc0c68b17032a2e8c2f58c1313ea0bec52083e7149610f4530855313e214fc07440418042201c40180af09da00b427487fd06ea164432285fb127a1d7c0204139868a1aba082c2fd05f1008640187f314ae20245f18ba3004230ec3ff819516561ff40c68b170fce041405787ff002a200a082c80b17ea0bcc28f8969182627d4195838b106e041452b88030fe60cac1c58837032a06343f38b1716562e8c5bd806116ca290414280630d9202640568a4b0aa6298442689f101d104164c282fb07ce02b42a9884d12ea29041428a4b000a2984271849c81d3174412585a6804300b405787a709da202427480dd032a06e407487ff0ffa063443b8021015e00543ff402190160cfc2fd84ff050a259c49483e5046e238c112832d03360674122857705fa2924010831f123204ec04040af90121ff401684e9101a06e443b854501ba02bc016880d01f603f441040af90da1e3c19e831f00b602bc04040ed8b1a00b202dc8eb0271015630583ea805b1ff4016805b100e0734076826706ea094412f87ff00aa069c10f80cb068e0bcc0d281d50546202451a8104834b201c4048231097d03b63ff805500b6201c3fe8231034e15ec27680ed080201bc30440ed8ffe015401681cd043e03b440480eb0fa61f542bd87a508961bdc1f785fb068e05fc47c416b87de01d2082c80908961e9440381a70a961b9c103829681db087c01681cd068e1e7c47c87fd00b6201c11881a714162054076816b0086098c11240ed900e08c40d389f904f209dc0e581d5044903ae240886480b71ffc016821f039a0d1c02a87a700b6097c12888090896136a02dc0550ffe016c225821f005a07341a387a70af610bc48884da80b700b410f8a0b020a05ac40487fd01be036c1ac87ff00aa07341a3879f102a09ec4328195031a2e8c60980cb05e6016c47c818113ea1e9c2bd8a830bf603ac16087fd043e00b440a87ff032a01543d388b901d203b2075cc3b034a08c4030840109e6288407541a586562d9404c81a4820b1ffc0ca87fd005a073410f83470f3e20240c68ba30fce2c5c60980cb05e6016c4b480a50a3e2f8c4fa832b07162cac5fa8a83092609dc5208063106a12bc4268975013210f452589c5020a30ec0f381a516ca01844c28811063509ee24087fe820b06e408241a59482018c21e89c504961f9c5958b17071620d4257884d0ba2202428f8be317ea2dec0d285a7050a24ca139c3e509e505560aa8364843f01543ff857b09da208c30441cd832a073440380550ffe202c3fe827300de0dd42fd86c50b46087a139c7ff0af601542768608843f116c46a41f3900e09640f941dd8ea627fc23841cd80aa202c3ff864f039a168c46a41cd80aa1ffc2bd84ed0c11047616080ed87860de401040e1834620d4520843880cf092c3e8402d8ffe015408e88070ffa03b422587a51006069c01682f30e9e0bfc0e687ff023a201c02a88030af6069c3fe802d046203b4146819505fe1d3c22587a50b2213b40cd828f01b6038443f8067117e127c1fe83a30bf61b144a9881f146a00ec51e83e50b7e072431f41cd839a01bc1fe8375103e03642a586e907a6024c10381d703aa03341518a35052d0736401857b09da274a0e4c21f0dd903b608e88070ffa08c40d3856b130a02cc5d18c130bd62d9c5418b7b17c627d417d83e701da02b44e2818d032a2c5c12583a7170e174442c8b9b0fca209c382827300aa200c3ff81cd032a20243c280e90392235422e83d48393202402a811d100e200c3ff857b034e1ff40e6819501d20c843c3877d005a09440c6819b0462164417984ed091e21fc44f82d909fe17ec16083dd0602107c0ce8283039211ec13c83e103ba013a139cc3b13422f9c248836105362c7c4e78a411495098e0ea836283bb1c541a841cd9506015440187ff023a201c3fe8231034e15ac4c280b3005a20244fa82fb07ce02b44e280ed17c62e8c60985eb16ce2dec1ae886500de0ff416d889f03ba090c17180e9139e092c58b8c3b04f62e1c58f85d110b22e6c14d87e50399092e58b8b2b0fce272a08ec18d00aa200c2bb87ff0f4e00b4276801505fe0474225800d0e9e207c25482a908aa18dc07082b704a21dc431680cd03020c14476411d84961ffc0ca82ff00aa200c00a811d0aee1e9c01684ed0f0a099400e826308961d3c25482a908aa038415b80e90a1a23b2131c055100604743ff8785032a0bfc2bb880901d20eca125cc3b00aa200c3ff801517ea065458b8ba3182600b417987f314ae1ff4541880917c6094428f896913ea0cac1c58837095e092c030898505f60f9c269424b8af62e8c6098a8316ca1f9c5958b1710061fcc52b89f506560e2c41b84af109a17445bd809907ce02b44e289771372169c51086c8823b200c28187fe805b0154401880b0ffe) (ReplayFast.packedGroup 6 0xec26f87ff0af6112c2fd819d03361d3c03d83fd0746105c0198055113e15c417e802c80f7000c1d182f680ab06c436088030b22137c2e9863f0ec60154089896b07c9015e030880680770654001880300761f1c26f869f0c8a1b042fd809c809b200c3e38203011900ee0ca880300f600ec2fd807b1006164400183e30d82137c1d182f70ac215441ff804d0f8a287c2e0804502e610c422180570a09013600186c11016203413281b1009900ee0498551031a17ec40387b11006000c36084df007602ba049c00307460bda03dc80309be000c0c6807b101a1f1405b89390bf61b5436980030f4a024c40140b780c2201a049c5c30ffe15ec225874f07c210bc1438061076d01ee2fd88030ffe15ec22580930d8a236440387b1031a1d3c2e183e100f2000c35d86bf114a01ec0e28927053a0f9412085f50e7e1d042bc4093816e01842fd8003031a024c2d587ff0e9e170c1d183e100f610c205bc061100d02be2e187b10ffe1d3c225857b07c201e404e403b8076200a026c8030b221ffc225857b09be000c02a809d009a011204ec7ff0e9e112c2bd80030746164421888fd0066158410a40938006200c3ff874f07461ec42bd844b085e0ec424388fd00f201ec21885fa80f71ffc3d888030af6137c01d4079820627f202ac80304161a7a026c2a7118d00f632481530c7d00ce3ff8393117900b651d80450d3e10c2010c7e7165625dc3338bf51012147c5f18c3d163e0a6c24c81910d3a12540b78b64802320340d88032800700b400180110ffe1ff400ac06d04a22024225857b04ca203427687a504d2097c174874f0b8616e4403828d06ea08c40d3854b0d8a091c0ec82ff104207d416081ad0246227c06c88ed1006113c37b8953013a147402b84488023202c01088070022213c3ff40118022000c3fe8021100e00b403687a71016096c12e864f0ffe0054401819d12820472010c01109da202c001825f005a1ffc01088090f4a069c3fe88d10bf621142274021800600b412e87fd004206b44104021805a1ff400184e9002213b4405825f10061f0c0ca83750bf61b1439485910dba220a008c80b0006203413882590022200c3fe87ff101e0a22008c02d000620344058259074609bc138825f0ffe06540dc80790ffa213c403880f06ea17ec362864510160fac394801101fa2082008c80910160f9400882c90a1e0d2408c401190121cb409383e48007013401087ff089615ec01e874f085e01ec3ff804d00421ff40168055100613b42bd844b0f4a1acc00180cb068e051c036803d032a0dd43628011074617ec0ce80751282190c324810c80f70f44403405580421ffc2bd844b085e1d3c026803d00aa00843ff857b089610bc01687fd00da1d3c02687a509da00f4118828d00f6158c47e849f12a605c41118179103d01ee01083a3009a1ff43ff828d046215ec225842f005a01b43a787a5007a01841ba86c50b22105420c83dd0912036440f87ab01a60e24415842680ab201c4888454800700b43fe806d00421ffc3a7804d0f4a13b4225857b007a202c1d186cb0186213c415896d0b72201c0d381950a9610bc02a8803028e0dd451a87b30d66113c36281d903ae1f5c00188450de602fc2b28487086603d202ac093050e01841ba86c511aa16444f2404d805a27cc01687fd0ffe00f4405884f100e00843a7806d101a06e430088031036112c2bd83750bf6211402683f30f1d013607d80fd104100f6010802d01ba0154405803d068e14b201ec80300f6137c02a880b009a201c016802101ba170c01e85650aaa06344fc87ff035e009c13e85fb089600341f08771085e1884066881f0b6a23b201ec02d009a201c01085c301ba1ffc2bd844b0e9e00f4010804d00f6201c1d1874f089615ec01681950b86137c02a880b09d2037419f85fb031a06e41f08a35050a24d42cb89f90aba09f42c0403d831a17ec1f0842f007901ee0168055101627ca02ac021009a201c3d8802d00f615942af855500aa03b436587ff08961d3c057405590060134403802d00f6157c2aa80210f621fe42b284e10b8606343ff81af00a902be47e850080f702bc010804d100e1ec407684ed0d9601ec3ff857b08960aa421786fb07a6072a057c021009a201c40184df0f62170c0c687ff08c206bc4b3805585fe0b942cc404d804200b406e80550a7a203427687a5009a008401680550a7a20343d284ed032a1ff427487d50fa615541ba86c50ffe17ec22583a302d61aca026c04d0a5a008401680550a7a20343d284ed0ffa13a41dc83750ffe0bfc2fd857b089621140bd405590061ff40168231034e01544058317004203743ff828d05fe0a3c00684a880ab200c26f87fd005a13a41d180af0f8602dc1ba86c50b2217ec49e8054816f1ff401684e9048502be016880d0c2603ec07e882080b70b7c17582d8804306740168809004203143fe80e910160d1c179815501960bb43cf82b100b6201c27486cf14161ffc2b38147015e2504464892b047e0abc0de81bb03720d640ef87fb08de02dc29080ba80b713a406e81ad06ea0104410823f01de016a074c0c5015e208a062c19d005a202401080c51016282c3fe87ff068e1e7c15880cb05da0bcc0aa86cf028e02bc2748941119224ac11f887706ea06ec1ac81df100e11bc05b8111017503160168021015e))) (q (ReplayFast.packedGroup 6 0x6e443b407b801e201407d80fd104101de40385fb026601dc013800f100a037409b814d028e200c272882f028605440d588d100da211411f8135027a02040a94077804e201c0d58133001e20141b988090cc206cc5f98be101ba04dc0a78985031a1f9c044814714ae200c3f9810d150a2c5c2578b2b109a2d9c2e88c13174623440368231033a29044fa80af05f602b452589c5139e01dc03d81f103ea22420a9c8090e9e145a040c259010104ce007880501f603f4410408993ea0caa013c80b067e003c402806d0372037443b814704ca04cc50e8803004e17ec4f9819d0336139452482fd0652022409a812f042605440058081003a1e24404880705d225b43f4823111a211ec15c837912e2073a0a3c80501e60d2a0a2c25f00150466305829281bf0e6402b40a381461d3c2f3898880ef276458f84cd16661f943978867051601da06dc7e708fd02363ff808d0e960dba06cc9f505f502de0cd88b913cd003e0ca800f11ba000a046c7ff088e11141fb850480ef03ac41383810ede03a2018c0ed070100865f38118801f003c404880b04a206340018031100e008403b87a70cae22b43ff808d09fe17ec367881503d6078406c8541125102360078809101600c4010825100ee1ffc16d80db01be000c40387a70cae22b427681950d8215ec2fd819b117e1b3c1ac81eb028a03641f28955078101de406880b04a2066c0ce8077011a0b4a010c00310060f8c26f880910161ffc40386c1031a02dc24985fb06a6008432b87a7143e1f14456890e8043202c0ca89f3004102de0c688030b22137c3ff81950af6000c06e82db00420fec39087d5016d020e59587e7109901de40582f304a2203445c8314806306540078809000600c440582510d9e20540f583748063202c27780031006020c3e2800f101200c4401859100061f1436085fb096201da041c803101613bc007880904a2000c40683210362020c36080310b2217ec2588076828b1ffc2528879094d04e63dc8c08824f15a443441238ad22ff208ec70510d104663828bfc822b2e245ce4113970e2162088cb87173904361c5883682070e2c41a40f9834620d207bcc3b09f103d661d84e681db30ec1b540eb987a13e2074cc3d06d5036611b822481a707440fc40cf8af6051203cc0d500f1032e34a80f6818b0bbc09c40c393a6201205fc219101902c605880f881770a1440040b78ada1b0432b84ed0ffe15ec4018a1f0f8a16441f1860b09f601142958539121e0e641c9816907760d3c3a588e303420b92057c32b1482018a04ec02708d100865418003031a27d41958c1301322cac3f38b170716200c3f98a57106e12bc42683e7162e02b44e280208127259c493407b837207bc112402190162e8c01089cf1482292a03bc93f091501d62e88856807b174c02b402d962e161a007c195001e00f403a8003101a13b41d5825f005a01ec3ff407580061b04007826510160e8c301403d832a00f446e8002807b003c4058265101a097c40384ef04a209a43ff82e905fe16e42df87ff0e9e112c2bd87a510420b044ea848911da0e4c08a4011917201da007c02d00061ffc2bd844b085e00443d8856d032a1b0400788930bae0aa412783d507461bd4233400f800615b43ff857b089610bc01e880b05e6000c2b687b10ffe15ec225842f0a76003c14082b704fa0aa440f808d0621003e40580030ffe170c2b687b10af6112c217874f0cd2207c03a895d02b2003a03ac80b117207ea01ec80d103e01ea008c7ff0af6112c217874f005a000c403803d00ea00443d286cb012600b40f9807481270d5406780d3090e103c4ea83a30bf6065450886f50e261bb43068056811b25744fc4075807a201c3ff857b089610bc0018075007a201c3ff857b089610bc3a7802d0006262c1d180c30b7213ac35988c70bf60654360872901260faa03ac80d06aa0df436582c3037a15d42a540558a0a23f4442403d805a00f44038011034e000c40387ff051a202c1188363051e036c2ba403d80aa00b4403803d101613bc2fd8195101a000c2e086c10ffe01d444f83df07fa0e8c20a85570ab203aa03ac0030d821e943ff844b0af60e8c03a83d9083a062c0c940758ffe15ec3a7844b093e23f400186c10f4a10c4168860d00e900f640582f3081a06044c587ff089615ec27788c70d661d3c00185fb032a1b0401e808d0746015c049c4310c1a06d2046c80b05e6112c4c586c70c66008a02bc6c10c7d015602a8057101a1ffc225857b085e00b400184ed0756244403dc80b0006195c22587b104aa136a02bc7ff0e9e01542e1844b0f62015c12f82590cd1015e02a800300f6102402b407b831a1ffc225857b085e01540168003001d015e3ff844b0af610bc275874f03b9003e3d8880b05e614ec1a080cb0e9e170c2fd88b9033a066c1f0836900ae06c40e185ab001e05b412b826a80af112c3d8880b068207ec48884da80ab1bac403403b946a10c2019c953004900b60ca85fb100600b40c68003074600ec3ff82d70e9e170c225857b0f62137c1f08079006624a421883e5038a0a7435a88a50d7e0a4c2fa822f121a1442019c803005a0a143ff402d832a200c26f8003005a1f1c1d186c10c8a1a7c0f1402d8076200c00180570066015c405802d100d00ce1bb839f07fe0bda016c26500061b04401859107c6) (q (ReplayFast.packedGroup 6 0x201c04a83e90036170c03687a701ba003c225896710a2008c3a7825f07c205b40ce8771018e20841ac82c10016207c0a68391086e24ec47f40179016005c3ff401b85e62c5c04a8a41004e203427287f300fa201c3d38b6501ba003c5428251032a27e4595827d05c21ffc4fa819b033a0d4c3f380170896003419589d700c6040c52b80ad013223944e281a312b6092c4bb8951039626d45fa87ff12ce03740ce805b174601b4406801b009e02cc1ac896f0016209c0a683a9043210dc05385b30e4624ec11b83031706146c28c890f16f502560c687ff1012009c40680a509ca01f440387a704a2202c3e18a150cbe097c327825b001e2e8c5208967012a275c14f83b2812b27d404a85fa814b1ffc08c8a41004e2034272807d100e1e9c4b385fb13ea2e8c03680dd001e02541a5807b01e2208204ac19516561f9c58b800f150a0cac08184af109a018c0368be300fa2d9405689c504962fcc405807d16ca201c013880d012a0f940b085d701be02920b0cb7b03aa1f9409b83930e52238c36186bd0e961d540b0827f0dc218a410a413797e6202c2f489310429046606e880900b62e8c0ca806d17c62904013880d09ca01f440387a716ca003c542851f13f217ec3ff89f505c20d4c0cd819d12ce0cac4eb8063020602b44e281a30496046403e800f033606744eb8027100e17ec036880d0f861e9c2728967012a0f9404984cb0e6a08dc2008707032104665fa801b016601d43f28081104e242c0528b7a81672e3c5c886c90c82083c49d8266814b009c40684e500fa201c3d380dd001e1f1432b86c107c6243c29a893b04b901f606e800f00da02940c6807c814b200c1a5807b01e2208203ecb17001e2a1409b8985016627d417d807d095e0f9c0bb87ff0e9e1fcc013880d0f4a01b406e881d1746095440582f317ea290421e89c5074e02940078195004e20343e2806d01ba20742fd819b033a275c08c40a596f6090c2f58b2b0fce17ec0cd819d12ee07444eb8a5711ca256c4a8829102f2064c5b388270b86259c1d4821907c225d42d98335170602040d78be106ce0104128805b0dbe029419241779012065459582551016063458b800f150a04dc4c280b313ea0bec1f380dd033606744eb8035138a25dc40187f300fa068c52b87e70bf61ffc249851f17c6009c406806d103a2e8c5fa8a4111ca256c4a8829103e604743f28b6701021e9c4b38353104e064c3e283e30d82195c487888112761faa053c7ff00da037440e84370b0a1c8c49d8895049d02964b4880b014a029c0bb87d884cf23ac21b40a79016029431780a684ab0374007825500da0d2c03d80f11041098e4c28a1308ed0956013880d100602543e1806d04860dd42fd86c504a9097645a843684ab252c2414137846204da127c7ff0e9e11941c989888233200c18483a30b3612c422b811884830e4c1dd421592160852111c809089600943a78393044504760f987e5136a05c404040f5965608a44a880f4810325f408e808082f317ac5bd82910326209c1d489b502f1087e41389b5043d08564338214847707545c1890b0fca16cc4ed822f804200c210ac0f7104e08541c04179970616cc10c40f58fce26d2040c1df01ea0202018c21900622fcc28f8178843f2e0c2d983a9043100c609380308433152443780f7070203b40ef81e1026a251a10ac20b01d900c607b81df006104e660381350271084e413820b92fa077a09ac13517c503e621080f8840f13f4210420382ba117a0facb2b137607d20fdc7b703a107e6130830a8317062c4da41cb839624dc0eb41078746144c08384ba81b317c443d835681971ec42f283b480cb071426880ca8007019406c805d05ba2a140018a0683eb1f9c14841f38bd6072a0f3c8ef053a115c29841e3904e0ea443380eb03c60e020f2c94703c1078e4be81df01d106ae0d5813083c3303426e40f5981603d20efcc0b09b907765f48bf881d7304c07540f7982603da0eccc130b8d044e333811283af125c08941d58ba2044a0e8c66710a9073e24b8854839b199c42b41cb892e215a0e1c9c103c906d62ff8b70835f1cbc5b841a586f2010c3498806816f06e405b410f84ca043a058c0b50161068e1c7808281cf039c04140c189e210ea057c80d0f4e13940574039898a132414a401b8036006440580c10071068658f8386821f2034128810f097220220c9cb7b0bd6242a0a3c28705ca051a0c8c1bd0f25062e02e895082f7201c1b7817a8303200c1ed85370a51025640184e50f86025449e417b8f5a19fa0bcc661101105c60ac882682d70c741994135826a2f820b4c79913d905662f5896e82ab0ce4401415397061f9c4da410380c6040a096c6df01b7281c06d4073825601cc21240db8ffe27d4408812c805b2cac4ec80db031a00b20a8c75f07ea1b32024c75f0091031612280c4829f1efc36d412397d2048a0a3c81f0b69050e08e886f0cc22fd209bc1a7096d04d628f87de826712ac149410d88c61d7c1d1859b08e503f60cd8424815f20343e280ae81f7108421140af8cae1e52044cb6504950206076838080f72014077894e804f009c3ff40778d8a0dd2013c1950bf6003c40280dd00f604dc0a6802700ee213c12c814710060204272801d13050206007880501ba01ec09b814302a2009c03b884f04b2016c3c7833b00da) (ReplayFast.packedGroup 6 0x17ec0c6819b033a2c5c1bd894112ee261446e83a30b3a273408c8b7b009211cc4df84d512a20dd442280770906209c04081f3030a0e1426784850dbe1c6c1b3897517e606d410b805b027100c6542880300da27d41958017140e1ffc4088175098203ec4e280831656008c2f68a4102762e8c40587e70062201c5b2803f16f606341a38b17049625dc08985fb033606741bd8941025e16740a5816704ca00740dc862b10ee002c3c587e106da0b64173833a807f00c44038b6517ea202c542880300da27d41958017140e1ffc4088175098203ec4e28083004617b45208585174602ec52c869d00a21e8423c8985029a273408c827500ea17ec0c68b17007e03d44048be312de147c3f2882710ce25f40ef81d90702040460389470b661e64131836680a300c4403869d16ca2a14401806d13ea0cac00b8a070ffe20440ba84c101f62714041802314822e8c0c6819b033a092c1bd807502cd012e40386570f4e22b42c287ff08960344012850b07260e444738087009613c409f88ed07ca181425681328063202c542880300da27d41958017140e1ffc4088175098203ec4e280831656008c2f68a41027604f45d18051101601b440180230bda16143ff803101e61e8423c8253036209941a0862b0bf6053440486c106520e8c22580d1004a04441c98391086213c40e98665001500c6405880300da008c2f6813b027a16140188b670bf606340cd819d06f62504097859d007e2024128834706ea05f411f81eb0192025a028cb7b031a01841ba81a7035a17ac43b8b17130a09144108977139a04640fd80ef019209a426a847d104e01440b582ad12560b64042843480a309144058709068e2fd406b815f17c2095c3fa819e807f1b041d187a70ffe112c3a785c301a2142c08883e1010e10c2018cbf5150a200c03689f50656005c50387ff102205d426080fb138a020c595802314822e8c05d8a59031a066c0ce8b1704960dec4bb8985139a046407a895102b207cc41383a9043202ac0b44023832a1f9c542880313ea0cac00b8a070ffe20440ba84c101f627140418b2b01c6039416d8ba301762964011875f11ba03645bd818d015202cc58b880716ca1e9c12581d50bf6066c410894110c22904119809101ea209c5c183a9006201443af80d907460d0c00e810701a606242638634806300c43b9836700be098a018ca290ffe08bc0188be302461d3c3ce80a11261008e07180e505b6200c05480b3007e17ec0cd882112820b0443083790046017c405851f1006290443082c116ca2a144fa832b002e281c3ff881102ea130407d89c5010606341258b7b03aa201c3d38b1717ea1f9c5958ba3017629644c289cd012226fc07a882717060ea44338167000200740c4805710061ffc00b8a0713ea0cac40881750176296458b8a85130a273407a8b8317461d3c0438263014224c41b3816080af2f8c4be81df03b20e040808c07128e16cc5148117171d008e40387a7031a0e8c3ff806d1012214402b844b0e9e170c00688cb0412207c06387390802028401186b50d6e0e4411c817111fe167c4f0405f80be15aa08bc20d0ee61ab408b416790061ffc00b8a0713ea0cac40881750176296458b8a8516ca26144e680f501f627141258bf5022a02ae131836680af08f440387a7101211043a7800d118a0f2432a83cb05ca059a01fc8030ffe02cc40387a70746038c16d8657115a17ec410833710c2062434a86990d0a00fc02b83ed01560f92059c0e3035a2082043c0c70165017e043805e81fb06b407e411192d625ec284409196f604445c18a130315011e02387cd0122161423641718ffe1d2426484a282bf057c405413792a2006e5b289b90036201a08acb65100e1e6408a8827090a229c10c40718fca04da00dc1cb136a01c400d869d0add00be3dd802e82db0f8c3e2890e814b2cac4bb89510149031e36980c682c316cc3b9879d0273048c0ee886f03c207641c081390201057e5fa80fe82a7131c450411994b2281c4fa8027139a08a2085cb7b16ca054c08840bb94b202ea066c0e903be07843308bf5128d02ee52088e4815b1ffc22289088033202c10886c91262177400c839b06b6042c066815e80f702ec4b3807a81431ffc1c984c711f602b204ec8090ffe120410280a10726131c24684a1056a027201ec8030b360e8c305803c815b02b43ff410985ae2d9a081cbe10bd62dec2bf8b2b162e092c0818193104e006c50982bf1325040e5bd89770bd625440e787e702f103fe4048be30a3e006a03dc07b0125035e58b8b2b0fce035a078c80d01e60c3a06fc80b17e619840f140dd92620dfc3f740d792a201c2060c10901fe035c2cd81e6813309840fc81f3013102ce3a780c10165031e3a7881f0183239c1c884c28167030414340ad87261e8a053c59b131d02963f38070813305c400d40958746202c3248393098e0d4c1dd817f05e20b6420182a105b62492040c7e7052101f64058bf5032a147c0388b2b12a101ee4948a4508a101c65bd82910226006c413819302222d944db4063921a230a02dcb7b0bd626ba027c0e501c601c2013c4d9140e1ffc4fa8811139a07f200bc0171006003c06e806d00f60d2c078882080371f940404017831a0254013807d100e005c2fd807d100e0254013880d003600343ff401b8ffe009c40684e500fa)))) (q (q (ReplayFast.packedGroup 6 0x147c1288bf5002e281c4fa87ff1022008c195817501f22a144e2838f0106000c40684e5130a166c4e685fb0016003432b8be3014a2904101402597462a1400b8a0713ea1ffc4088023138a2cac405801f031a2c5c4bb87e701520b6c28f825117ea0cac0ba80f9071e020c001880d09ca1fcc03680fd00c20dd452b85fb130a1b142cd83a3014e009c37e800b12b6254414881f3006e0e8c2cd87e7101a139429b871f004a05543bd810902f100de1f284f30d1600c60bc80d716ce00345f1402f8ffe1d3c05080ad11fd00961d1859b09ca14dc090896b07ae011416287bf005d008e19581750842290421e401f97ea2a14001880d09ca005c50389f506561ffc408817501f21084595880917c21e942fd818d162e1f9c3a784af109a08cc0e189c512ee007c03081a7046227d400b8a07101206341198b170bf620343d287ff08962a1400184e5065620440ba8b2b00da166c1d18077174629044c3820312a2008c5b3800d028a2142011cb17165627d419587ff102205d421089750466070c4e289770fce0a444c280f9095e2134404874f17c22fd44058103023a294c460809f008d007e40385c317460f844038a4112ce080c19a813680130e8c3af89dd08b6268a001c0030ffe0024401801f100e1634427401f900606740184003832a005c00487ff0b46000c011882309da1204401806b0ebe15041c68287003e14f427687ff0af620243d286cb0445007e40387a7003a23840c183e50b26054c2fd8734801306540018803101603cc132872b00060024403802309da200c405834101e6032c3ff857b0902099403683a30bf606340cd819d0a820bfc0128001037200dc0cd80e3084a02dc1608379003d00de01b8429118e28b449383e506f2157402481be806f113421f896306e1009640387ff0af62024225891110a1002600180231006202c129880901e209940284003832a008c4068037100e000c0c6864f00962dec3d38b65002e1ffc4fa85410b46002440687ff0b4615ec40387a709da1b2c01280b1001a1be40c182870ace0f12004cbe3001212043af880d05fe12d41fc87110e32176a004c0090746168c24088070c9e1d7c3d384ed0b260bfc46a815107f223841e583c708261014113883080132cac3f38b17140e0384195881102ea03ec2a9884d101a0aec2d1848117461d7c4c28593074600241cb82ff0c3a27340a886fd0d060fe40e083c70afe092c03840038096202c0c68b7b101a00dc4038b650046005c02b8b2b031a1f9c58b8017140e03844fa832b0ffe20440ba80fb0aa62134011857b0a82202c0258b7b101a00dc4038b6509da2964401854d089625d41c98233126207040fe857f0496242c001814900a615cc41081a510c1000e4088bf516f6296440189851746209c24282190b662e0c4da8951000600144af821a80af016c4048b2b0fce2c5c50380e113ea0cac3ff881102ea03ec2a9884d101a0aec240854114b226142c98027139a0acc4bb824b0226015c00c89310eca1b4202dc80300a605242b980230ffe15ec40387a705fe06744108359058221842b58379047a135c215404b91ba00dc406818d100e195c3d388ad1006202c1a3802309da01b400b87ff0a8215ec15d804b07ca202412885fb033606744a0805b0292091c029832f0ae60e8c410835905260cdc43083cf044a1d941bc81890a8e08f434a817a80b70f942c983a30d82222c2188691012a105202bc0fb10222fd44058985139a2e8c0e0806701fd012e3a7857b0902201c2e186570f4e22b4036854d00b2012c1968697011500fe4bd896b0a2900de011806d002e0dd437586c50b260e8c01f875f006e119c2ea85cd11aa055c24087fe807f2cac00b8a07100600fc375898509b203ec0708023101a202c0c68b170aa61f9c42681ad14b21ffc4fa8541004e204400a89cd05662e8c059897703360674410894100a220245f1807d017a00144ba80028093202c0bf804880a301b440187ff033606744a081ad104217ec2bd854110160e8c1ba86c50066047c51a86a307ca07a4024c2f10f9d00fe2298023101a202c401806d06ea07bc0f881eb047e06b43ff85fb03360674410803b128220fc35180c910120504020809680771b041d185410af612042258429007500ce3ff823100da0a340194023832a008c4068a85002e281c40189f506561ffc408817501f627142608b2b010600fc3d089851482273408c89d9031a2c5c4a880810092114c4f9880a80932dec26a858d13e6075c4048be11746037a01fc03f100e03944018023101a03cc07182a510161ffc2c6884e807f03944018023006320340798307035a194a011c023032900963ff86cb00a20092011c06d1006008c2f68a4102762e8c5428017140e27d419587ff102205d407d89c50176130452c8b2b010600c43af87e7007e201c5b2864f109e17ec0c6819b033a2c5c125837b128225dc4c2812f0b3a23741d189cd029601242398b7b137e135407a8113104e0ea45c1805700b6096400e81b906860c6400588770dca0cec27a875911ce0b640a9897505ce15f40c28bf3099e085c09c405b8f4e08bc10c8be317e61b2c22587030551015e2d98a29171e045c5c840518726056a01fc7e7002e00c43af880300da1ffc54289f50656281c4088175098203ec4e280831656008c5208ba314b2) (q (ReplayFast.packedGroup 6 0x2004024803b100a13b443187fe809300ec2c98804808f1e143c58458808b1f9c5958b1716f625dc0e881130bd60222021c80100061ff2020c22b04421b8a01ec8d7073900ee3fe80031001003e00787fc806f211c3b3400596562c5c42680048067202c404851f17c62fd458b83a70afe1f9443380f7070203b40ef897d104e242c1258194801f000c0078804804726e44da8022806322e4187402f8ffe0e4c2a640298ffe27d419583231022281c541823300b9004612c801080432f844048b2b04ea242c4138951136a2e0c2d98021028603ac0668380804b301460187430049008e0f981590045009e3ff85050a461aac01c40258e9e033c1c9833480171ec4005401f83ee254448589b5104e2e0c2d9801e803b064c00e401f87521524093801e80471f94413886712fa007e07581df01d20e0200ec9510215006e49885dd0fd9000e0018194802f201c26f875f08c61f1c2eb899d0a5e01340c0822d0a6614e427986ff13521aec35f86870e661eb43b583c0802b201c1e6869b0cf1002e225857b00f100164a887e70afe092c485821e8007000c00b87ff021a202c4f98015100e01b40c6880b000a0cfc0dc87ff0006005c00585ef090209943d3801b07ca17ec0cd801d01c62084160800b02560054403806d000a06e43ff8003002e17bc2bd858f09be008c17f880900020ecc143877f08ba10fc3b681a5102500760ce8a49003e249c11b855d0d7208940bf802710e6202417a88df05b1006e26f8966802b202c002833f03721ffc0018017001617bc13288d100c217ec0cd819d13e61b142ef80271011002e40589f31016001400a81b900061394403801d04ca166c00585fa802b001400a880b067e06e400184e504ca1ffc03685fb0336067408282fd1492166c2d0832900161e241114015901600540028807003a06e400184e504ca166c00585fa802b038c07282db000a06e400184e5101609943ff806d046200542cd83a300ee063441085fb0336010c00581050eee1e244048223130e01a401740158336013a002c7ff0006005c086818d0fce2cac58b8017140e27d419587ff102205d407c801b08420b542a9884d101a00544038b651746202c00180050bde12043f980231012094400f8931004a2dec2bf815f104e242c12589f1046629040ae4025900e1e9c32b88ad0d8205b200fc0250ffd0056002880d000600a400b8a0713ea0cac3ff881102ea10840308985139a070c00187f31016006c036880d000a17bc0c683750d8a17ec0138015140e27d44e6832b0ffe20440ba8a4102b900564f8801500da1ffc002806105fe08c42fd81a706ea202c00180170bde203427287c5003e234c0ed81eb0076159c404810f0a860de402188210586235440c803d033e1f3a00acb7b0bd62e8c3f38b2b162e03e42a9884d12ee07440af88271216092c5b380150902163c1d186fd05761e9c24084e500f61ad433b806280531f540a740278ffe0bfc1d1857b0b1e13941a6844b0f4a1d3c0b9803f00521724139402588a22914050401b800a20343ff80e30152006c40387a7004a12dc0cd8237104201cc1608379074a0bfc2154025901a1ffc002818d002e000c00d880705762d943f38b17174617bc2408a0713ea0cac408817501f2108459587f3130a0bfc4e681c30aa6213400f8b7b004600941fc85d908ba1d9406e857f02be209c485824b13e229040ae4025802e000c40680050ffe17bc0c6858f0036201c0118809003e2dec3f38b2b162e281c4fa832b102205d407c8421130a27340e18553109a0aec3d38b65174612043f9892d003215fc0af88271216092c4f88a4102b9008e3ff82ff0f4e15ec1a6844b0e9e003403c80290ea2051a00fc8d30ace02ba00dc06d0252202c06280a9024a04ac07187ff0af608c41ba8033059a0b3c41088090086046c02081e903da0aac04d808e800b000c00b87ff021a005c50389f50ffe2044011832b02ea03e454289c5071e020c59580030fe601b45fa8025031a2c5c3f3897717460014030819b100e2d94125819d06f6290452b88e512b625440e589b5022a04b41b3400597462a1400b8a0713ea1ffc4088023138a2cac00f880b04a200940c68b1712ee1f9c28f8bf5065605d407c838f0106000c40684e50fe601b44c2859b139a00140138017140e27d44c289cd0006166c5d18a850ffe204401189c51656007c4058251031a2c5c4bb87e70a3e2fd4195817501f20e3c041880d09ca01b40d380770bf6002c520820312a20a440f98037006100164038b650f4e092c2fd819b033a290410189510396006c4da8be3022a00341b3897500161b7c12481bb06b226fc52b85ed06e224ec05c8004806f13943e2868b07c613cc06083e4804f000c3ff880d0a6e009c0018537099e005c1d1859b130a2e8c5428a0713ea1ffc4088023138a2cac00f880b031a2c5c4bb851f17ea0cac0ba80f9071e020c40684e500da01dc4b589751482261c461899304921e945b381f517c60262013c807079a230a012c80b003e147c5fa8017140e27d43ff881100460cac0ba80f9150a27141c78083000620342728b2b05b602a40c68b1712ee2e8c01288070f4e009c2b585fb046e29044b380a7100e1f9c58b89f506561ffc4088175165624a43a78be3003625441198202804f00944038ba31016007c0c68b170152) (ReplayFast.packedGroup 6 0xc342bd848116ca00b405a805b009a1ad45d18027089600540c680290b1e0064019402d80260b943ff808b007a201200fc9510fca26d42b7809c803b022c40287ff0af600a420380c28037101404588050ffe15ec2408541100e10a428a80270d6a063a00bc1c500ca0e6c32482408027008c403800710fa10143ff80110116201402f857b0902004c00b858f0b1200a40468014802f001c04588050ffe06dc1fe8090802b008c5b2808b1506003c3ff89f506560c8c4088a070842201400380a50386271413a8b2b13b22e8c5f1801101f2068c403805f0a821f9c5bd818d02262c5c3f2801d12a2209c4da859317c62014240809d0ebe006c11d4011811620140088595012d004e011880710fa10140458a83001e281c3ff89f506560c8c07c88110842201405281c3138a0c3402f857b090215045b287e7005e112c0298931038a2e8c10086b5007e2dec013800517ea0934406400d900e21f40458805036e1ffc2bd84811012026405885c3001a1d3c2258a390796082428a804103320152005c26504b2213c4054007800e022c402800f0ffe12042a08023100e1ae40dc818d0bf60164401858f09be0d6c26389270016061c4048259054e024a003cba3001e281c3ff89f506560c8c21080f9011620142bd88110a82008c5b2880715061f9c59586b9031a17ec58b84af109a001c02c8803006a118c4e2880b17ea08cc125849b014620245f1851f010d001e3f38b2b01162a0c00787ff13ea0cac19180f90ffa063458b84af109a06742fd819b0372008c40386b9138e2e8c21088050a822d9434e801310160994031807d00da06a41948803006a254400389c5136a2f8c016896f00ea00c2009c5fb0ebe175c1168023100e071400a8081002620241bc8382802b008c04588051006163c00b40078046201c04588050ffa170c00a83e50c4e18943a3874d003e1d9402e83c1079205940b1800706dd0176345868909e5007e011801513d2244c34483c0800325444da8b830b6612142a4801f10de04d40f2800080b306740cd81b9100e02041a188b900ce01ac12f836d0ffd00860118b650fce2cac00f851f004100fe0078a070466022c54188050ea2017201dc48501390096485802480631f94012c8270139008e04588050ffe12042bd8025012a200c0118079011620143ff857b004a06dc3044023811620143ff857b004a00c4595808b150627d4195800f140e1ffc4088175100a12042bd8025012a09b44e28809046601744ec8be10fce13044268ba3007609944058bf3031a213c3308b17004500ee3ff80250362022c402857b00061822018c1b70c11008e4a88022804b022c402806f0ffa00ec3ff8ba3001e281c4fa832b102205d407c83e70466070c54189c5034615ec24087e716560ffc1fe8887074601dc03f880b17ea01a44048be1089600c40c684ef1006295c58b87f303fa25dc520895b01b6254436f829106ce07cc0da87e502b2209c4be81430002021403081df065200fc012403b801e1ffc045880500de12043fe83ff07fa221c1d1807700fe202c03085fb0112022c40281b70ffe15ec240854100761d3c2258a39007e01641f285bf039213ca04ecbe31012202c5fa851f013d0226595808b15060224520800f140e27d419587ff102205d421e89c5100a08cc10189d900de202428f80e709022f8c3f387fd07fe0ff444383a3174601dc03f8bf50156022c40283fd001e0e8c44383ff0ffe12043fe806f00ee01fc5fa897516562a0c0448a41140e27d4195881102ea10f44e282330406276440482510a3e039c2bd854117c6027405380a9049201844c240ab831a2c5c0d080868153266c1d18999099e10b42fd8430814f2e8c3f38b2b03ea26ec0e687e510ce00040ef897d104e056423581ae814b27d41194023900e2d9c011408796562c5c022801d0fca021a04fc867013d021e4338086813f082c000408784260002009c013016e1ff2001c81b000500a6045800f0051000e3fe800310090006000808701ed026e04583ae811f022c047409991d22032039c08b00e5025e04587dd1019025604589d08123022c431408f900a15ec1ca400180020e02045c0030ff902265208438800303b400080e880430004010401f8002007a011c001004500c60008030810f00040754085800206aa041c15110190206000854e80fb0004098407b800202fa03cc00112ad01ce0e3880c80e30d3440640138002004a036c00105a501ae000831280d300040b7406780021fda006c00d1019018e00081b280bf0aec406405b8c9e203202bc0011079014e412880c80a300044c0404f89ee2032026c42b1019012e2d1880c8093197c40640438cba203201dc7a5101900463ea880c8003000402188048003010c00888030b1e200400087dd0ffd000601d8801032a010c0088803101200042c787850ffe071c19888d480771ffc021880509020044401858f1076065401d804b11aa00043a785b90091012e0e388008093226440040118ffe010c008880b100a208c2c981c71001011e4fd8a07150608cc10140118022065201dc6d5100a011c36988d480231ff401d8805100213b4024804b0022201c3d387ff0fba15ec3c282230002235416183a506f202da008c7fd100200ec402804b06820044407880905860ff41ff88d5103e16e417487fe8097))) (q (q (ReplayFast.packedGroup 5 0x112c21f880917c6003400a8b7b031a092c02287e50032001c00a808b1506003c4c284d90ffe2044503820713ea27340e189c501f2068c402801300de06340228b7b12ea008c40382ff087e00342db844b0a8206e400481ff002e008c40387ff00162f8c5d187e516ca022c541800f000e261426c8811140e081c4fa89cd038627140c6824b162e20142a087e71656035426789311326242c4138001013a2fcc32280571171005e1f2802a8013008c4038007002a1ffc00581b9002e2d940458a83001e261426c8811140e081c4fa89cd03862714402801300de063412582ff087e00342db844b17c6202407c81a30a822e8c2c980370aba0024040880b17ea147c24d80868033017c008805b0032009200bc00301162014194850713d60a9c03e8a24802b1ffc045880505fe10fc006844b101215042c983a30046201c2e988dd0d820ec4445880b07ca2784194887d037201ea009c44b1012022c40284810b2601cc048808f05960144401400d811620142c988d50135001e0118807011620143ff8007001a010c02485fb002610fc01e40138ffa008c4038007001a06f42b585fb047a1ffc48a887d011620140db857b0902150421488c7124d003600a85fb011620142a08023100e1ffc2bd8481002610fc00683cd0a0a1f6c1f285cb0d8213ca00acba3001e022c40285410046201c3ff857b0902004c21f84291262001c0258bf51506281c4fa832b064603e44088421014a070c4e2830d16ca1f9c5bd8017031a001403880288027022c40287ff05fe008c403800d07960b9404588050a820f343ff80070af61204143805b003a003c045800d0ffe20444fa844b1482011c0098014803b141421487db126217240278013002f2e8c0458a83001e281c3ff89f506560c8c07c88110842001c05281c3138a0c340118b6516f6063401940138046022c40288070a820f341f285d31115003600987ff0046022c4028007036e201c43e805f0022006c21f82e508962f8c202800f140e27d4195832301f22a0c4088421014a070c4e281a30af612042a08b650fce2cac006819707ca007400b808b100a001c0db801d001e15040cb83e517c6281c3ff89f506560c8c07c8a831022108405281c3138a068c240802316ca201c3f38b2b1746007c1cd80a10c322c5c1258977002a254434e8293136a072c3af896f0061007e04588050a82065c1f2829d043a102c279401784ea1a341d6804d00720e841c884a11746005430b869d05262c5c03a875f003d00360078023100e1ffc04588050a82001c02f801110fa101400b8b7b002600345418a0713ea0cac19180f91022108405281c3138a) (ReplayFast.packedGroup 3 0x15043ff857b09020004214800916f6008c40383a30b260bfc03983fd01062fd44988a83140e261426c80f91022081c4fa89cd0386271418681a317462d943f3818d049601d40028023100e003c1d1808b100a164c3ff82ff090201cc1fe80830022017c43e81b70a8215ec21489310a0a2a0c503898509b203e4408820713ea27340e189c5061a2d942db8043003600dc1e686110fb61724027888b16f600ca002c8d5000a242c014882700e200ea004c023100e21f41d186c10fe222b42184001801e281c003898509b203e40458a830ffe204410389f5139a070c4e281a3100a0bfc24085411746164c0118b65100e)) (q (ReplayFast.packedGroup 2 0x22e402840019746008c5b2800f140e001c4c284d901f2022c54187ff1022081c4fa89cd038627140d188050a82201c2bd8481000210a44988005001606e4001818d049601d4004808b100a164c1d18023100e1b04218897b0a2100265bd890b104e121458b880b17ea29041018020800b001c007808b100a) (ReplayFast.packedGroup 0 0x40081950bf6003c04588050046201c3ff8481000a000411a884f1006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a000000080009000000004000800088008000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a000000080009000000004000800088008000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a000000080009000000004000800088008000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 75, 87, 91, 107, 122, 156, 159, 175, 205, 207, 218, 234] 0x4000400a000000080009000000004000800088008000010100000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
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
