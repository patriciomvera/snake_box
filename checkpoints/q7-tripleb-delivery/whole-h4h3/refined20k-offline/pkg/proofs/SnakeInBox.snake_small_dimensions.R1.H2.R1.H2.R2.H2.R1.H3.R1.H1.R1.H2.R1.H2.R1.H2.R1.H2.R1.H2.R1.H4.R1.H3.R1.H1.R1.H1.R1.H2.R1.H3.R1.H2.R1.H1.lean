import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1857032aa)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b617c2d853) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39452865)) (.fork (leaf 0x15623445883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c23746d89d)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459833) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842e851) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224447889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1d439833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bd)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4f01e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233448851)) (.fork (leaf 0xf61bc3584b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744688b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1161bf)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x104a07) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c43786d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1141df)) (.fork (leaf 0x1021e42c839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x103163) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1887092ac)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xda1942682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e821) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1a432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459833) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433849) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc3583b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61cc29833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b5)) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2744888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1662ac51883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac33863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3686b) (leaf 0x124898))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43683d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11318f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c434831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c32829) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1121ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12689c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15687c)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842c821) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1d22a452889) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc53897) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x63e)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x10e18d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x130830))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee15c1b817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a631c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10a139) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc31853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x1622b44682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x12589a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd219c32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(finish h)⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18ff1862e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1151c7)) (.fork (leaf 0x1ca19422825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045f8bd)) (.fork (leaf 0xe619431843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e2344668c9)) (.fork (leaf 0x104169) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43a86d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1be2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1181df)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219431825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x610a212422843084)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a472865)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1e62d459893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1101bf)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1141f7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021e434859) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13e2644b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6704e)) (.fork (leaf 0x1da2b44682d) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b9)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d4598a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2744a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61ec39863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x87)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11718f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3346584d)) (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114a27)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1b434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x185703604)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x110197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10c175) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224447889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a452889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bf)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742681d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631c61883)) (.fork (leaf 0xe619c31823) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2744c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be3746d85b)) (.fork (leaf 0xe618c29833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x17a2c4568a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133836))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2744688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15629451883) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1111c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc31853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x10c163) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x188f0a2ac)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba354698c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xea1b432845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc33857) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21a433829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2d44a815) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x15a2944682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45b899) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b7)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec59893) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1c234466851)) (.fork (leaf 0x1d61b435863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1131ef)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x131832))) (.fork (.fork (leaf 0x103153) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca19431825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b472865)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1568fc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21e434867) (leaf 0x123816))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x10f18d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e43a869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x17a2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b3)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619431823) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1a233464851)) (.fork (leaf 0x107169) (leaf 0x124818))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d639471863)) (.fork (leaf 0x1021f43a85d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c436851) (leaf 0x129822))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14227c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x10e1b1) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109159) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2444688b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10e1a1) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10d1c7)) (.fork (leaf 0xea19422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1141bf)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1101df)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1422741081d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x101163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ca38c62865)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bb)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2e45a895) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10e1d9)) (.fork (leaf 0x1e61ec39853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x4e01c)) (.fork (leaf 0x15a2ac5288d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61bc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10aa13) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x12223c46889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1161ef)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc4b837) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ca35462845)) (.fork (leaf 0xda1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b7a1b8c21b0e461d3438d435785262f2414641f783ee2d8a1aac829105e2df21a6cae516e10ca64f289e703d50c9e2248576864b1aa45af43238b2e15aa18dc94306350c864c2897d16f90c7e1d983b503d10c760c5891f0637251c10543198d5a2d7a18bc5990ad50c5647288e903d50c4e2b58301875e0eb40f4418b9236062c48f42ff91c625d217ec395073607b217cd015204909861308e5c85ef098472d42f584c23962176c2611cad0b9e1308e548487090c6b742e5848635b2171c2431ad50b861218d6885bf090c6b3425184a2358216ec2511abd0b6e1288d5c85b309446ad42d784a23562129c2531a850b561298d4085a7094c69f42d184a634f2167c2531a750b360058d3284bb097467042cb84ba337a161c25d19b90b0612e8cda849b0934660425584aa32c215ec255195d095e12b8ca28493095c6504245992609141248c848577091464042b796ba223215acb5d11150ace5ae8630855f2d7431742ad96b2188a155cb590c41058e5ab816281332d6c04c4285875207a2140cb6d0a2e09c6188838684d3085433088f10ca909967378e7104c70c4c5b642619ca20004729425f8fbe1f843f187e50416236446e8b7c83e707cc5b1425993d227ac0f542539a6e086c69c42519aaa355c0bfcb6302fe1cec5b7424b9a8a2ed46a342479ae235cc0dd8b628487358c1168d648483348c6908cf7175e33e2005c00b1a3a3432005c25f04c20974671825b19aa09646628255196e094c121824704960944120800b20464084623400b80163152120c24118c509461288c6c8497092c63d4247848e322a121c2431935094e1298ca884c3339467a425f84ba096c1268d091a1633dc67c8ce519e233846698cc119722e7465d4245848a31bc1078c70848b0914639425d99ae088c66c425b849a0964661424d84b609741268249048a325464b8c8f1906321463f8c73022a31c212ec2571949096e12a8cb284b3096412b8253194d096612a8cb484af32740018c9e84ab32ac10a8cac84a7090c1268c988487091c1218c88848f092c1238c78849709441258c6a84a309441299021203e3112129c00b18a509461208c60849b090c1248c868487091c1218c76848f092c1238c688497092c126901f203a310a126c00b18a1092e1208c5e8493090c1228c748487091c1218c66848f091c124901d20363102124c00b189d091e1208c5c848b090c6328245048e406480b8c3c848f002c625424584823162121c243048a406c80c8c3e848b002c626424398b609065ad8c5680172d5c624400980122fcc005423d80122fc4005423380122fbc005423180122fb4005422f80122f8c005400780122f3c0054005800a2e34003422d800a2e2c0034223800a2e240034003800a2e1c003400180022e14001421b80022e0c001421580022e04001420f80022dfc001420b96ba2d645bc41ed96b62d5c5bb41eb96b22d745ba41e996ae2d6c5b941e780162d4c00441e180162d4400441cd80162d3c00441cb80162d3400441c9968a002a0e3cb430015071659a800a837f2cc400541b1965e002a0d5cac700150676562800a83372b0c00541999582002a0cbc9c1001506564df800a832726ec0054191914a001a0c7c8a3000d063645080068317227c00341899136001a0c3c899000d061644b8006830721a4001418190ca000a0bec863000505b642f800282d7217400141658e8e001a0afc745000d056e3a1800682ab1cfc00341538e7a001a0a8c7190005053e38b8002829b1c54001414b8e26000a0a4c7110005051e34b8006826b1a5400341338d26001a098c691000d04be3468006825b1a1c003412b8d0a001a094c64d000d049e3248006824b191c00341238c8a001a090c643000d047e3208006823b18fc003411b8c0e000a08cc6030005045e3008002822b17fc0014113800e17f40024111800e17ec002410f800e17e4002410d800e17dc00240fd800e17d400240fb800617c400040f9800617bc00040f7800617b400040f3800617ac00040f1800617a400040ef8006179c00040ed8012179400540eb8bc20022074c5df0011037e2ee800881b7175c00440cf8baa0022066c5ad0011032e2d480088193169c00440c78a72002205dc535001102e62998008816f111400440b588820022059c329000902c61938004815f0c9400240ad86460012055c321000902a618f8004814f0c6c00240a5862e0012051c2e5000102861708000813f0b7c000409d85ba000204bc2db00010256166800881270b2c004408f83320012046c195000902260c88004810f063c002408383160012040c189000901fe0aa800080fb054c000407b82a2000203ac14f000101ce0a6800080e3052c000406f828e0002036c0b1000901ae057800480d302ac0024065814e0012031c0a500090186051800480bf0284002405d813e001202dc07300010166038800080af01bc000405380da0002027c06b00010136034800080930194002404780c60012022c061000900c602e8004805b016c002402b80b20012014c0570009009e0168000804b00ac000402380520002010c0270001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2da2350c80b16d11a661118698813311bc04c469f80020ba2117c22f13891a6e4678b6a8d2f23345b546958436055a349c22d0e9101de10a807681ff03fc5af410982122d7a080c10116bd040e0818b5e820f041c5af436386c62daa017c20f005d07e60fc8b6286c30d845b5432b800a0caa253c4a716dd12be2578b6e895b12b45b744ab89562dba29dc2310a7507d60fa8b6280cf000c033469184361c6a1c4c38916d90dae1b58b6a86d30da45b5436586ca2daa347c8c916d51a3611e8b3e87230e445b64387870e2db2345cae116e11a265728b708d0f00245a5468595ba2dc2341c81116d11a063d38b648cff2b9c5b8467595c62dc2338cadf16e115b62b68b708cdf0a3c5b4429185222da21abc35716d1195e36d8b608ca7085432a46518dbe2d82327c6d716c1193636e8b608c971b645b04649901a2da22a3c80916d112f600485e285a712f42618b7a85872aa42a38a0684af0b4c1618d2b1a5a09046868d1319fa339412b42c38586192432582c319ca095c67f8ce7058216cc2e282bd0492177c15d8c7d172631fa325c2c319f233f467282568c9333dc67e8ce504ad191e1a0834703d119165b7859d16de05ec2f0464396be207433483248c8325bc61289748c7f2d8c0b8820103f9114e22981e88c7b253c4ab8b7c808f011c0f6463b9512309c54045df8bbe32422e7c5cf1fd118e62e78fe685870b0c68c45c58b8a32f22d9c5b3199518ce5b5803d00920d92318c87d132e246a317cb650fc61eaa316ca8f152a0fda210c41d08422dac43e89228c573f0c55a8fc48c4b3b0c1ce8ec48c4737e43f38dfa8c432d943f087af02a61f6230ecf1312923c5230bc9a516c105b64b8816d123502a65b5836301520d92304c8b7068625c2303ce370bde38d2302ce071bf237ec5e5436786ce2daa301c98913062dac19883628c030c4425745ff96d60dac5c8836683f707ec5b145fd907e2d822fdcaf515de2df22fcc32112e917de4a2894116f90c8e1918b7086ff19f41bf45f58a3a069427645f38e9a1d540f545f1967218922f7c84916c117b65b4829b09350a2e5b4829b051617ae115822903d117a633e86d68bcf2dac0928129118d0e361c68b6c8bcb1d5c3ac81ea895312a45b745e18a42152a166c20f0c11096e5b287af18161eaa129c7270f4d01fe03f80a303d1094639b87e10fa9093647888ed03d5092e76183a11d89090e4b98c2b12dd002e12585e10486094412a8d5304a6002c672824d19da0b341208d0080170b34120825b1a0a346c0058d348bc3091c6be424b9b1e36342f0824b1afd178612a8d4f05ba0b9416ac2471af5095616a85e10586346c12a825b1a0d178669882c31a2e3432161c2551a06339412bc24519d10956122824d19dd091616185e10bca095412b85df048917962e28cbe8bc316cc66645df96da2d8c64780551919177672180071c89176673e80051cfd175e74588b71d1917567a684371e9d174e2e98fbb15563ee22e9cb6b1f72143c7dd45cf9fca151c7f142cba00a08f4803425da01a0024807425b849a33cc12e85b304b63342126c2cb0b9e171412645cf8b66333a2e2ccb916ca19ac65d42479ae2091c5b4875b1ae516ee0b9820103f516ce663846f199116c65b588af131a184c46445af96e22be43bf8ae48b5b0c2c1a082e88b57000419a82ef05d116a65b2872f16ca2be441887ac8b4f1eb45b245a391ee197c32a45a1936622522cdcb6515f61ea22c6cb6502aa054c3d445839416308450645718f4a2d922b0c08b03d9154e5b88add185a2b92142c3a50509153e2b88b708a970c44252454993a627540f5454796122d92285cb610db2142c2a1c6e5041514fe40e882116be00fc081453d8d562d7a25bc4b7097207b229cc0bd018207a229bc46908ce07a229acb6d086e0e42299c8d711c2082a298c87d130623bc57b891a8a23247c61089208a172d8436c812d0dad1416381870516f914065258a47148a292410586fd0dfe2df2278cf9d149a3e7a275c95512b6082a274c2fd071d139e0d0835689cb2dbc18484b709c312bc5dc84a889bf0c241f683d889a324144b743c5920a0f12267c8a903d5131e48188a912e11316482897089832da441f8793101d12fe5db81f88947293c5298b7c894327844ef81ea87170e2c5b6449d9b5637021fbcb0f07ed126e1458b6889332d8c0fe8bb903ed1206290838c825f1c9438d412b825604bc36d447f9f9a08c47e74473978a0a2a238cb6905620f4a237c67f16c111b67738efa88d73d6c1178f5c88833fbc220444588b215aa221c80f16d110b62168ff8888310b47fb443d948e29145be4437886e2db221dcb15161a2df221cc8ad1191060e51e8b6e829b060c0a644078b96101a21ac72b041510c67ce84bb1f3d10b67f982331fe9101e4c689a9080d102e3cd879903d50ca61948adc880f22b44b943f98e722dba1fbcb1716f90fd63cb879503d50f8e3528b5e87ab1d4454443d396d2088414441fd83fa2d8a1e8c7db18361f4a1e7c13302b6082a1e6c135041505360a681ea879321f457b8a06851b0a345b4428985122da21e3c4ab17ae12b21e2c90303d50eee4568a84871f0e3c5b643b9846616ca149c29316d10ede2b78b7087532d7c4c686a4870b0ccc19681e886ff2c743e8437b84361e2c391871a86ef05ec252437395f6) (ReplayFast.packedGroup 6 0x1a52412c36517a20da240cc661160e1c2a40bcb5f103a1b8c331898d06492046583887d141104be3a5812e8e1721f4385480f96be19943718324901b283c506887910171cb4105480392fe262c21e48018e5a1b223fec9cb139a07aa3fcc81b0fef1d4440947f58ce61f8c3f8c7db181a1f5a3f5c0c50f351f9e5248a4b0415117e22f845915f219c225fcb63097e07da229c75115322a32228c45108a5068e01980c3034600ba3e7c30f0d3d1f360b081d68f9301cc038856a8f8f204c41f47c596e216642b587bf844e08940f447bd8bde0ac42a347bb9076205435447af8342069c2a347ad85360a9435447ab85de07a40ae8457044a1ea60ba86948f4f118c23081e88f4b073c5de81d08f3f080410281ec8f370ac414d81a1052913862708b6e8f3300f410281d48f2b2dc457b89d10ce11c6e1a4834b03d11c4e45a896e8e2326244c1898716d62d7c27d803f06c91c3e7918f071dd63bca385c9831235162e5b784b50b1612ba384cf7b1f250bd67b78f4305e91c1e78c8f2c8e0b3bbc78447039dde3c0a37fcec91dbd1bf61328eb28deb3a7c75945dd9d3e3ae22ebc5dd0bad1bce6ff8e148dc337fc70d463785be37a2303cdd31bd1177e6e98dee85af0b5c6e04247848e36722eccd831b3917561238d968ba7360c6cb45d18ba617443898f708ba717547be45d18ba20bd43888f448ba30b9c3858f2e85cf0b6c3848f1a85b70b6c3838f0485b70b6c3828ef085b70b043818ee085830b043038eca858309942ec8eb484cb099416082db05ce399a132c2651d410b062e782c10dfe38b22e7c5cf0dfa385a2e7c5a50dea38022d2c2df0de637aa16fc2df0dc2375216fc2d70bbe370a16bc2cf05be36b2167c24705ae3662123c2cf048e361211ec82f047a264c5578b05167d14b6595889289af2cec31b443f9672257a164cb390e1d0b1e16482c685f710fc17d44d58a5a135a0b4c52d02d1026e2d2809a85f3174426a4245848a1c6a15dc2451a260aec2e98d28859f091416782f91a2911fe23f85ce8e2f1c5c2e7478d9f363eaa3bbcf991f551dd67cd8fa88ee73e647d447719eee3e223b3cf771f0d1d9679c85b28ec73c44793475f9e1e3c9a3aecf111e491d4e7878f248e933b9c77e47479d7e3b523a2cec11da91d0e7608ed68e830bb475542619c42098239fce2304c11cf66fb8e0a8e7737d470547319bee3832395cdc91bbd1c966e58de08017002c6dc4723801636da38dcd13059d091638d824519d51c6e6738cfe84bb3ff412e42e59ff6097216ecffd20010b567fd900084ab09546d042bd84aa367a005c2550016368a12bc2bd1b0d095638d82d505ca0b7412b82551aa11c6e15e8d8a8e330af46c4425d9ffe0972216cff10859173e7ef85ce8c733f6c31c447f9f6e11fa38bcfb508fd17167d985c48e2b3ec42e245d58e263db22d9cf4b0b650bde7a482f688d73d1c23585d51ea911ae2358f628e271c443898f410baa3d42389c46b1ebd1c46795870b9e2e1c2678087079dda1c1676e87039d8e181e75885d984ca3a72176ce6d05d90b8e73582e285c339a417045d79cca0b6a132c2e70bae176473182651ce517662ec8e808baf175c74742619c66098216cce3105b10b4671782d08bbb38ac16042e78dfe0b9c2ee8e290c0e38e22eec5dd1c8d1bfe70986fd9bfa1bd66f386f39ba21b866df85df9b520b7e6ca82d7848e3602167cd270575091e2e9824705be0b5c6a48d25059d091e1238d748ba7344417ccce719f5092663f8248859731f4124425d85f20974165900a84bb097480942f985f2174c16590088ba70974808447f88fe3f2c2e98fc088ff11fc7ea45c58b8a3f242e98fbe8b8b11fc7e945b38b6617547ac45b388d63d9a17bc2f70baa3d5a17bc46b1ec90bd617a85d51ea50bd62358f6085db0bb417a82651cf50bd62ec8e8885db175c74b42e385c60bb41328e7885db176474342e38bae3a52170c2e105c6099473b42e38bb23a12170c5d71d250b6e16d82e104ca39d2170c5d91d050b6e2eb8e9084c3098416d86071c810b6e2ee8e4e85b30bdc16c86071c7d0b662ee8e4c85a30bd416886071c790b462ee8e4a85830bb416086071c750b062ee8e48857b0af417182571a9a0b6a15ec2471af10aee15d82e105b20b446a542bb848e35da124c2c10b66171415e82490576177a36fc73116c9117e22f89cf16dd1b764ed87270f161a4236dcf3f13123cf2189cb710b2a0c4a36ccb710b320c4a32dcb69035e17b232ac2150cb61952300cb6f0b2a180236bca890a462db22d6c0010b59055e10d844d02ba055a36ac80916d1168e10a85a28a0b21fc57b891c825f086c0974501948a291c282850085d30004177844b05d1178e10d81b302ee055a2e1c2150ca9146e1858b6c858b17bc16243b196e20ec418b42698f0a09a2004c51b001210bc2e185e28da701a402e83da8da3017c03583da8d4f2d7c3538bfd06310a3e5b4849b17820a3a2bacb650f5e2ffc3d6456f96e215d45e4856e825704ac5b045738ae62dc22b5c56b16e11b362ba8b70894b12945b746cb8f562d92364c7a916c9001e003885a8d8f0004435423184622b22360ca3916dd1afe5208b6e8d7328ec5b746b784662cda359ca3716dd1ab651f8b6e8bb708f42ed4105820a2d7a352c6a516bd1a8e3518b5e8d571a9c5af46a9901e))) (q (q (ReplayFast.packedGroup 6 0xb2c45047658db61d9217ac8a30db60bd22e8c62b11461b6c12488d90ba23e4a235c6db08d51c6631587188baf23642eb42658c56236412482651d710b8646c82e085c72364171474191b21d0215ec62b05792a763158256848f0924315824684ab18ac12a46fd849218ac46c86fc8c6f18ac12486368b4b18ac12485a485b7092446c862b05b50b06124862b11b20b0476f45d5849218ac2ea45cf8c5609242e742d78c56092416b42cf8c56092416742418c56092412042df8c56092416f8dee8e57002c395472580161c9238bc2cb0e2d11fe165847e8b8b0b2c2e2471585961c523b8c8a30ee11d9e451876685ef1b6c17b45b38db63cec2d94a9391463dca543c8a31ee929de0bc8694836f0c3c1eb41b3836606dc0f4429396d20a445d6829294eb07ac4d48871123529ae28481d1007e010c1f14a67951e2a545be4a5b886e26945b6831107ad29665b287790fc6096a0d7c29b035e0742082c107171e04124d4c8f511ee07aa335c3e7015607b21f7c98713510f9e1f383ef16f50cee3358b64866b0cd419d81e894af21343c946eb9a461bac6904a5596d206e4529c2b1052129467d28fa709e23e347c84a4f90f6082a521c2490c56364c16b4a41931210744bb4a3f872e0e645bd4a3d85fa0c1c1c84a3b915e28e64c189708c1b18a430682cc946f2d8c158817b03f528d67578b6d1da23b4c517c6251d6e3a647514a279d9a3b3c3128e990de925361658f97129a1e3423f8715144b10b450ec639088227c24ffc7d318261f424fdc5cb0a8d091641f879104891e063c08b6493ef1f8c33987d48aa7172c2a944cb949a132c5b749f5886e0e1a4f9c51d0a5222b44a2ca9715151c8e43a8a06801718ac391800b12563642005c2bd0015228e7b488311ed518ae6a286df1a8d0b2e3158b6f11462d8a124c9f3049225145af861f059527ce5b582cb008609224f8d00304b927b633b865293d706bc4f3c51709d927965b783110a2e12924dcc1ad1371278e33389df92b624622f0c5e116dd276e5338a65041514962928519150927660dc81bb15051f3610087cc89032db4188848093af1b4c3688108939f11bc33e83da938b2c6c4ee8ae8938710dc4d283e09383149428c8a8a8ddf1bbc35649bf862210ac1f049bd83d6128439c83709377274457449b9806600ba4dbc657023e193a43ccb6b0416203443c818f0d3526d65b88b1d0ce926ce58e859f07c126c65af86e50c3221bc4d7cbfb0d55224e339889290df21bc5af49ad90fe26a6334891a93372ff449145a78b4e2fec400499796c21b8c339865693271464276499196d61a5c34d861f155607422e1c6770b8520065b287e11001169e5b287e10e5a169a4c7cb5f0dce20ac18c498196c601445b1852102f606dc0f9496796d220d40d0828c82b71a040ad86ca92bf0c3434f4085806e00ba03cc08500f11bbe0c486b28ddb1bbc3768b7c92af3b8c45ccef91e1622e2466c8cd0d35254633e87dc873f0e7c0f6494f89de2dea45fcb69056222fa4a6cfa51f4e10c47c58f9090db21b4363494b83ca1d3a4a4cb650fc6199c15dcb650d92301c36542458cee1f42120c24504820aea4a3c0410c3604024a2c2cb0082092249ececd12773a8c75b49378342249a018c10502021b4401881ec926729f433849319f3a299c7cf492b9b4a08246d349299e260fcc78a492783da1e7c01c874e92432dbc2548bd50959243e7bf8f90921b167c2ca86749217373c6eb490184c60f8238ec5f30e3920a64f488de89d73c4c2758f1482ab1f5c0aa87d08e532d9439488290b4d23fe4918131123523ae4e8887d152e222a470c30f0949237e43886c691bb14945b1421f868a0cfc0f4421d843a087c0f448db96d20a6c0d0828c91b3397c43f8e60913f12d444f48d790fa28421e4c9d1152e1cb41e44299853e0a645bd471d8e3a1a4245cc7630e1e1d9479a876705ee22e2467c46f07ad23163ef88c48a7714ec5b748cd97f21a5a465c72d14962812425c7e11095232633081ea918f19ac33481008283348c690813b028207b229dc30f09c10836106853a918b1f945be48c39e163c8203cc07900ed22fe0dc8288917b01440d148bb8be62a0a45cc7731eea2284453cf83114b3e547d248a39f8614947e248a18e2e1c54216863905aa1104172489f89662dea44ec7e30415226e3f1869891330ae45bd4897868a0cfc2f548959bae37b2449c7e30fad224600081ea911b1974329488b940e057c507466f96d20a245df866e8c1f183c166488996d62a5c440c87d024f1a3c093869a90df1864372853c90d70c6c1058877124121a654b89c70475219e27b85f490cb21f4583891a90c72dac30d8aa90d1d218633c865290bf2d7c4ca861b10b5217637283ce90b72d7c334882d0d4921665b4829905520d5a161c87d0e5e0b0a42bc6670e1518c65af86e30cc60c9211dc7e7101908de11b823b03e5030e5838630817f02fc06181e88e97206c3a5881290ab2dac27d8853807e0d8a428c0bf01861e9a427c72d14ce2812426c5950b3e1a12425c7370fb10f4625283d702fe11bc1e8484984421faa422ca91151521065af80390282040a0d8c1b116f91d3e0e98bb303b10516054879f03a5050e0a2814316f51d2e3a7874b03d520de226844b03d120c64f68b7108cb11944f18b6e905f05dc34a4827833e) (ReplayFast.packedGroup 6 0x260c42a4ae589922b925f7c087095d25063b885d2845f2504117482f905e0c724a1c94317dd31365b481bb08e1312e45a80d6989322b44c18970988f3b0c2998ec4965b10945964c3f987e1a42622c7390d21310e4568a3898831dfc4e2437786ee2dba26cc52909b22a2261fc17f0e722d8c5b7852109490dde2908376987b2dc44e88bda986f2c4c3f287d4985b389c1528e2484ab09546c98d9a984b3b6c4798ed88a5314a45b64c1d96ca1e1c57d86690dbe20743404c1b8e5e21f460cca051866281a60bc6f10dee082a609c67d136d106620a841f08322dea181c3030d3d0dde5b7859706ed22be457860e9823282460f8a0c981f081c1018b7a981327442058ae8980f197c3294c0396fa1f9457f86ca98032a2c6088a8097cb2dbc2f0852106222f942534bff9afe17646d78db1125636442e9447396d2031414d8b6908e60a32597c24d165d2ff64798b2e96472c8c3434bfb96361dfc57c89ba82b7056c1054bf990e209343634329800203e42f58b7106512fd61e2896e8fef20fc3fb4bf38bca20fc4094bf19e3a3c7c30e8eff0e052fbe43d86da97db106c5bd4be3935228725f0cfa10b892f7603987c697b723bc5e540d791f626944b7409b8136035a5ebcecd0c4a2db259cc43716712f5645988b507e92f2e57b8bc695fb20fc2a3446596de165423285e091772a6445d473d95fa1ada398c73d0e6237e46fd8df11796378a5e9caf9140d2f464c188ef12f52f3e45a8a82979b10dc1eb830b16d92f1e5b88671183619fa543c0c50d411dc66868ce504811d9e21e8b7d15fa28223b2c7650ee116ce2d9877085c316cc3b342d185a20b8215ec2bd1b65095612a8db48ee32a1c3b84b93950e3e12176c46b1e323cca171c2e311b20bb47564a9385c63aa241ac2e31d4d11ae2358a9285ef3cdc17b47c781a22e4a294c52916c50a965b28835054a2d7a3c4c7890ea2206c3e34b9181fa2e425cbc015172d287607c8a1c978b10ac21b8bb490c3238c3308860978323bc5714ba3932a2e8a443c0f9110d2e164738b848b4f169c5b24967903a259a414c8ab10512efe2158b6c977320ec373864a9093172c42447bb8f762da25abc7850cc2194a56fcb7115ee272456f457d961615f24dec0fb13792cde47e886093732cdc5b441b588ba06d2336c0c11371112e22583a5061e16aa32cc7850cda19643294825904a2daa179c87f16ae0bca2ecc7190bb12ede2f7883f06ad2ed64c38974929f1df44a74501887a14044158324976722d445981ea97632c6433f4baf90fa2a5c3474bad95f619d205cc0b916f52eae3c38670974f2dc429b856c974719a443e8b0712492e8643e8b6a973f3cd417b4b9d80a200ba5ccc50d0bb52e5e3d3895e936b2dc44738afb0efe26d25c3c8e7170d2e4e06981e897231f9c3968a08971b1c9c348488781e623944438a1c971728fc1b54b8996e2172c2a7468d960a1a325c3c259170b2bec5c1c77f15e92e064de81ea820f041c5d480fe96ff115422b81e8827f2d9409f8680929f19844a749bd81ee03c43bd89bc85ff261c17f486390fa218a5bcc7650ecd2dde4568b6a96eb13c45b74b73859e0b5c24e892b1b21015602a8b6296cf3c745aeca931e6211aa5adca5d1f3d2cf61988b3d0c11027e04f81e896b32d7c1928bf50a792d5641f881294a31e443c781ea93e33de47bf8f970f1a1c5c21689f1088218e4528871496a723cc4c3897096032c043464b518c9230643504a1d8a92253643a86c68e0f1c1c17a47099f023e5c4a6878d1ef21c5c384842d1f4e1c5450e4b4f91661792267c8af099d2d365b8856d17be15ca5a5c75713c22a025a4c1d9172a075a585cb0b16c92d1e47c81eb116625ba446c77d0cf622325a2cce515412d0e32e877d129d04160828b5e913f1cbc54c8a06827f304c2b84139913e04e409f84b6968302bc0f64b3f9bc6188c6f68e02914f1c5454388a68b7716ec5b14b3d93062daa59dcafb07dd23e647c88fd03d5253e47e867b0ca513ce279894e8c0b38243028de31bd92ce65b6833105012cde1488ba905112cd65b6838d17a60e2a51cc8ef14712cce0f48539005d2cc64778b2f930e25c2194c77f0651086614d81d2842f085c10c8b7a965b108c5bd4b2b815218cc0f64b29931225d258fca871f052a9640f8aa50d192c564ed87e716de2c360bc8920905f199410544c9899229345b741b5836a20ba584c6df14092bd658e8ae895e70f745e983da9203221c4804af192b21ada577caf713922b82576c81d16c92bae40e86690d492b9e27d8ad295cb276c00181ec95c71e1c57d8ae895c328246048a0e95bb1e4c58d8ae895b7256c3f38ad780060fb40f64ad3807e0742568c17709492b3e4aa820a959b221c3634acb95f22ba2564c98d12e12b1e4b787131166102a562ca9710f12b0e4e48b1915d12b0636f81d49043206c41081d295771a6c0938aba957b2dac43e8a970d36222455dc18d04150196080806502052ad65b88221062d150e3718542955f074404481d2955b2d843258c010c992a9e05981ec80ab01545b64aa3806e06b40e8432996e22c6c1944aa1848234324cdcb6b06c22f6c1b4495796c605cc10081f8914708b410546db93362472165c2cb0db6228c7698ee51d9a255a12bc62b1b262d8c6bf892b04ae366c6d748b985961b6c45188b89143)) (q (ReplayFast.packedGroup 6 0x2be41e287f895a71b045b849c580de0f0c5b18a8315022a5c5b5803f16ca132c2f08a31138a1b045e08b64938b2dc457c87871389214e2f18b628d831b042b5898911e625c2265c59f0b2a16ba1e1c9d1138e2dc42328b6281bb2a5c5698b6a814f030405e827f04de0a0c41887a707862dc405380c1017a1e9c5b8883101ba24140da8b6481bb02740518001018202f43d38b71078620c42f280dd116a102c65240dd88662a0c5b58c59122a214a053c539043601cc65384cb014e01cc06e8b62814f2dac56980a715052b4e62c8a9915a532a657c8b64994f2dc445a83c5036a2d92652cb7111de1e525e9c72717a517566488ce50baa24ac24e460f8c52183a651c04105992bbe30386e18dc20b424e2c9dd17ee28c4540499b807e117205bcc4316e2165405b45238f0a2d9224ccc59150506d65b88af9175500a60148b7113a22f6a070cc27175103764568b7113a2086c0da8433014f201c3ac8083878a19c2014c28304f200a45b180a701c203745b080c5018202f413f828704de16543d386c101061b043d3859516c605dc633849911e62db42f087f915f62d9224ccb6302ee16542918576810714e4180857716161654180830f1386000462188ef04862dac38988b716da0ba43e7852110fe0bac24c8c0903da31540418a1f15dd1fe64ee8adc8d831e9c2ca8b630ae60c4c0bb8c670a471b7c585859507822db45b583110a4217842588483149a271c5068a0918b221fc1b184df97b20d82254c437134a0f6224ccaf713a2017c3c98c3d15ea0c0457943db96d607b417e82eb06d1020e4778af713a20f6c5578c59010511760ae845b8a120742219ca9713a22a0a1e0c8ad016d05be43e813118d1011641f87790ff100a601480450931029e0538b61107e05bc5b243bf886612f20b7c7790ff102de4c18a3912e223cc2b540a7814e167c2ca8c2719422d92053c06b01c2037406280c1017a09fc13c828704de0a0c05b80a710621e9c1e1845b02de00a4022849882df0efc1e040a7818a0a0c137828704f209fc05e80c101ba038405b8ca300d6029c0b780c5017a0374070828304de0a1c13c827f0182310c05b416f96d605bc035827f04f20a0c187853902b207b40148045093105be0b781ed155e143c041445b81c2037462c8a9703a22abc0e98b2b00e6028c29c43c388ba116c29c43c183da02ac05788ef18861e541b48807116e2a0a1dfcb630b7614845b6408393a2023457b88ef0106076436f80810b062d942548a1f15c5020e04184a90f2627120b7c029008a1262046c08f011a0762053c0b3014e02ac05783ed15ee23bc1de8b6b13360da41b088b70a1e2db45b1816f02ee0e121dec87d18d102de651806b016e2dc43d3856b0ae60c4c1e183bd11e60efc1e08b0b01960564291870b10fa260c49188ff09be07b402281d303b22aac36f806f16121b0457284a88a472dac291813d008a074c067850316f612f428f8b6c8a4707b405980ab015e266c1b48361116e143c5b6816f02ee2d8a0b7c4a90962271c2918a8a82b305bc0ac8694994701ac41b8ca3015602bc6528c43062605742f18b62994b2dac284836099471d3c3cf8b6299432dc44778bac984f16543c98b7089d32a245408c2709d22daa64fcc9f16de3fac5938fec993f3fac2cf8fec8e4b32446e387248c0b37cc3024bf796e227743444697864a2fdc18c412996d6179c0948c270d2d32763d086430d4a04941e74c9b8b961a8264cc1a716c5325e34083cf0d9532560ae87a8992721dc6394c919b761e046de4c8f96e20e9c646c59918d72dc4635856a991701140f64c858a1e3212644c96d12ca248a643cb1f1f2932162848c839492283a640c6f30bad2e961ef8ba507c131fe6918d210df61be45be4c7d99ca2d8468686eb059d31ee6728aa0989f37646f68c4e98f3260c63bc24d12e131d641a8eba98e726543348918915722ac45881ea98e307a4637c09107ad31b654b8a0e98d72f9c2a747858f061e140f5491d923230ac48e4c699306248a568cb6f0f4e0c445684c678f4e178a632c7570d21308e0c18c230d59318e29e832516b2010c15281d097db105c5f648a387da25544514c6185a2380c70c4c5f8dbe074262ec98718b92f5e30386f30bae17745eb415b8c5e056a62ec669124905e63348c5c82af05e40ab446b985a11ac31588d904920b9c79942d1985a0b422ebcc2d0bad0b6661682d88e7f30b439f4261985a098237ecc2d0df90b0661682c098bb2bec48d4c5b8e5a150a1edc59f0b2a19fa045c59d01160f6a451c8a303d93166555850f16d51e367c58b6f17263e543c688a109e23e9262bcb6905620a2262acb6f0622180404384a4917f2da42e488be98a710dc4e18c3316812bd647d8af480b705ec258405380a6016c1eb4c5180aa07ca619c3e100c60f5a5d4c5950b3e1a2230dcb5f132a186c352468b96e22bec473868a946b3af451a437396e223bc1b9468596e223ec3424a55903a204a489c9d51719244630e8efe9217381c302862312150fe62ca83f8826304c448989111575132e57c8b648993132426581ec922b262420e88ef12e122fe5b48a55175222fa360c91518661b02627ce051b9a181a572c4cb15c9245648a891314091b0648a8913140d13f627e8aab16d51ace5b786b318661b02125cec31d8a092c1cf48559312) (ReplayFast.packedGroup 6 0x2dac19781c0999b30cc17e4ccb96d60cbc017803719930ffc1b14cc785a22e5649e853086d70dac5ca8368998b161c61945cf8b9e175a661c773163e229645286fe99833e740378f9e997f3bd47838eeb17e132f615081d299771ce45c64ca990fa2a5c654471f8e3e1cd46324cb9844a325265bcb0710d132d626b8626888311040f44c4195f63102659c3a7083a031420a4cb1864225ea582c983115a25ea57fcb0515fe2df2098c41d152e2c1c06184210cc222ac0984caf83d632b633c8b568cb321f454b8b07140d038632c80e10dfa32ae3128e9895c7277458c8ae299531cb45084ca78dea1bf264fc871159932764a986b699231dec3be81ea985b2dac20e8362984b21ec5084bab96e22bec5d54289915a2a32049c2890126126a436c88310d91fde3c987f6862f0e9c18b4bfd90fa246233dc7910cf52c465888b7c97eb17bc4dc4be1874e2ff2229c9c708a52f36397813e97172d8c28e8b6c96e7086c5d94191960e21ec0c88c5c816b2dac02180b495af049419242538cd22c1c129493d9d5e2db45b58e9b0c4a24f2569cb710b2a1f3c550c5eb0ad529d64c386a494e32224434467b8cf6301a1e0c669078129a630f899510fa1a3a0c8c191141d290e49481ed07db3c4c1f68f14944f3abc5b68ea51d6e289a343c9ab0d0d28c67d28f9117c202da32fcf131e2a24a456b84ea8b87197c2e14a2590fa246a4f8c87b190520be4a1882e93bf19944ef49e7976627164d2897a9333150c192492f8446082a073c69701ce0c9246ec99514e923665ac853d0c3e07423fcc7f916d10a9e5b48297054e0a4245cc6590df922860ae81ae913b3c4c1f48f1490a71b7c0eb48078c261a922d3cb070b4d1fe614b82a905210df63be85c2805f2dac01b802f06fa0d9a31cceeb0491110618085ac817318e422040b586c60d9c05a80b88af315e42bd8b7a8fd7238c4d28bb48f1b19a442f83d103a11c266728aa08c57327c3c6446b992233945b942f5993e1c22173cc25192233942354249984a33946488c2d05ea2364124862b05ce3cb23d0cc9f13e10b2e6128c9f05951d266488ce514851cae64f88b88dff327c45045d1984a32446728c2d0ba11bf661286fe84cb32446728c2d04c91b06612874888db3094236424799ca091a32ccce519221bf231bcce5192218da2d2cce51922169216dcc251922339461682da8b9f339464885ce85af339464882d6859f3394167424199ca090224ecc9109390b7e6488ce505bd194e648872a801732440058dc91bc110b664f842c8883327c2204531984a3b8a282cc911b8d13a66488dc48817309477243d1932a187c35243c1932a21921accb710af2161c36643038a861aba17ccb650cd22c1c4a18c9685d3062c64b42c1831632720e0cbed1715059e3f0889c81ff261c4b840e793320d8a072c15d0d2903866488c2519ca3abc16040b7993e11fc51240a7843a1faa037c4c90446276a014c28704fe0304053806f016e22b45b588ef00522d8410d8bb30cee2d5c5b24029807e0a0c137802901ba0a1c13f80c116da029c03780b711de22cc45a840b13a22bdc57480e1194a22b45b588b7062214e41808b9705d221fc5038a0f01ca1cbc5b240e5943e2d240e8835316c617840ef848080530a0c137828704fe031405e80c100522db4053806f016e23bc45988b50816274457b8ae901c232944568b6b116e0c445b086df01ce086c5d980e481cf14e41808b9705d221fc1758a0718b22a645388a6f14d200fc557821901ce24bc0b38a991312261c42980fe82cf25d421b8c3303da00ac27440e790fe141449186db0676262407f40b796e20c4c2ca821b0ad62ecc47980b681af1b7c06b40e58cee2d5c5b240d7941230d458440b796c219dc5ab8b64810738146e7860680df029c5b68311018a030405e827f050e0a0c0378517016e2db403780a7050e0a0c06b8083067614c206bcb6b066213ec4f340b796e216542b58243078223cc5b58b3d13ce14d41ac86c08107035c06280a704fe0a1c04180b716d5035e062898911de25c2041cb6d00de145c053831100520314143826f05060cc44f38243166203fc1ac853480df029c5b680c1017a031413f8279050e0a0c037831313a2020c6138ca91751020e13f80c1050e029c141826f04f2031405e8b6100522db4037831313a2132c06b85390622020c5b280a7050e09fc060828304de09e406280bd16c22db403783010aee2c2c18989d10a72000406b83110f0e0394053828704fe0304141826f04f2031405e8b6116da01bc1808577062614e4073803f18862daa073c4930dbe0c440738b6309261b7c044816302ce0be44e880d70622148410282070382077c477896f086e314c1c441c18a42124c36f8b0b062212c42f08a4d0192282460884d310fe2dac1c2830281cf2d8c29085bb02c607040b4804509c215fc0e980c9019e15f2072c0dd15162a0c5b188dd0eb220143ab85e5078a2fd432c89bb086e2f345188c3308de19142708ae50ca60f4424287a11419020e3fc80e701ca32a44298a83100e1d643ab808290a7316454b8aaf04322dac1c283631656025c36947f98ff22a5c5b5803f122a2cc407f47f993a22a0c4038ca489972a643a88a82878731640e941c191de2fea037c21b10a601bc1e18b630a4207ec4e2875903822d9426585e115a6)))) (q (q (ReplayFast.packedGroup 6 0x1dc45ff84e91bae2cfc70c82d1016a3a6c6bf8a9d04aa1c942828ddb0e6209843a086231be2381c70e82d9106a3a8c75e8743146a102c3608b6516c234347bc8fd916e238445b48b6b1b9a2db42158cb30dfd02d674d8d7f153a095439285051bb61cc413087410c4637c47038e1d05b220d47518ebd0e8628d420586c116de13c47bc8b6b1f163eb4794872b0a621f0c5eb4095822e1a92049cad70d4900be5b08b65193200bc5b48b710b9634945af866906fa024c1d38ab5016a2dbc2b58b27169a2dac5b789c7193214a4249811b054a0a4c5a481e5012902d60178b6916e2172c04983a7156a2d846e68b651a3a2dbc2788f791f163eb468f402f96c22dac05a8509012632645b88b69005e2dac05a85090a522ed44c3843716da25c445b8cdb16c62e6c1638b6519fe261c4b888b316c62ecc0a8814f029629e45da899f134e19a464c8b6f160e34a409f86c916260a9441588330fc61f3421e8511031607b40c183f304c60adc05d895c805f2d7c01f829b0e9e117406f8c9916d222dc01785ff16da34ac1ba83ad0d3d037e4b8898906c22db2017c5b901be32645b588b70bfe2db41ba8379072e0e540178b630602331205dc43f111d02d67948fd91c222d943118dcd04ae13a43848dd70175024e5b08c991fb22dc474d8d7f153a095439285051b9a376c3988e1104c21d045b48b650c463bfc04980b50b96323c2398d0d0ee23de45af8cf717fe1bac274846b1bae177c3028e031c3a386416c82d1106a3a8c51a8ebd08161d0c36086fe816b3f645b48b6b0a5202d44188c9908f61f046968b5e816b2d946e6825709d2375c7948e110c461c2405d409399322dc45b48b6516d6338c2848be708aa115c35e83a70b961f1c5c48d250126126c074858716be0a9414e8669016a0cbc5b646bd96d62d945b48b6f0a1220c464c8b0708f634b45af8bb50cd2261c1be897118c62ecc53786bd0dc61b9435a814b029e05443f387db1a5e2842671ce1116ca37346f18c991fb22dc45b48f8b16de3eb47bc84f11a3a172c63d8bff09d2375c59f8e1905a2349a37fcb5f0dd62dbc2788cf70c463a6c5b58f8b1afe3eb45b68eaf127a18942988ef91e161d8c38782e10ee61bfc7d28f95163e0bdc65f86fd0dea175c37989f996c6364c49585a481773a6c6bf8a9d04aa14146ed86051c3a0b6441a87250e6209843a08b6b1f5a2db475786250e8e3aec3e18ed10bbe102c70186c10176338a3e1cd7f16c6364c4958cf28f832d945838669130e0df44b88d2917661f0c3e0814b0d9102d65af8987016a0f8a08dcb65160e04fc50089f902962a2c35f811b02fa07aa697c87b02cd34b614d845a9a572da429c85ec9a532d945838b6f176a19a44d3899f06fa2ecc0a5814f027e1ab441588330879349e74d8d7f153a095439285051b9a376c3988e1104c21d045b286231be2381c70e82d9106a3a8c75e8743146a102c3608d2519ee2d7c3758b6b1dfe2db4757893d0c4a14c477c8f0b0ec61c3c17087730dfe3e947ca8b1f05ee32fc37e86f50bae1bcc303846b1a1934965b480c50bd9347e5b88b690b963a6c70886231afe2a7412a85051bb6378c6f88e071c3a0b6441a8fd90e4a1cc4130874116d63bfc5b68eaf0856189419787471d7632cc7688b5f19ee102c3758c7b0d822ffc2748dd7167e3864168893d0a623be478587630e1e0b843b986ff1f4a3e5458f82f7197e1bf437a85d70de6181c2358d0c9a3b3a6c70886231afe2a7412a85051bb6378c6f88e071c3a0b6441a8fd90e4a1cc413087411f5a3ca412b84e91bae2cfc70c82d11d4628d475e840b0e861b04671893d0a61346e75b8cfa9a330a1c2a34d178a922a2a68ac983115a25c21f4cf131e2a0fa41f88b7a88b700fc22d413d827a04e2551c5091545344e70e82d89a233e742648f9e9a1f25c45b68d0b93120d82684c779103a1aa2451c3f31145341e3f085e514a220fc2a34b418bca152454441b78b2a07a418081b6809330cc0248b409a0b36bc274436186c20d8a61aca85186a2a02017c0c1005d1f3e19a87ce98e30a146384bcb96e227445e54d03870a33f2680c65f16cd31be1d78c6e99ff19843be4cfd86022e5c0f44cfb9d9a14c267ac03f04310dbe1168c1686c30dbc1b04cf38ba61272662c79f198a303a017cb6b066600ba678c041007e1a3a3bec77d13d9085e7898f1514860fc41f4821686570e5419547e18f22170a349c73714961cb43f0869299df31642c14ced893a3762675c49d0c0d33a678e8ce79e263c5449488a299c73e2c5b78f7909e2338a663cea51d6d228e4ad88a2944f181c6404a259d9a14c47794745944e14c2297caf7144914ae21d8ae8859721f463640eb8cca256c492409581d614a404a42c796da0c141ca838e858b3bfc6f8890b1c3a0b6441a8ded1c061d1475d8e191da20b442058ea30d823adc16540bb9c32331a041cdd90105025605d80950a560b14163852e99cb2c7c7ec8cd48107378c59f8ded0105338e77f8ef919ad15861f083dd060a1582670ce1905a1337e24e8dd91bd92a9e1f08c33154d337618583d699b72dac01e839b06cd336667b8b5f16c23434375863699af3c2c3b1870f16f22e7c3b98b1f19ab3e547d28715016d0dae1b58b6a99a707a4668c30b0d3d03362c380cd07c11e365af881d0f19333e4e389448383) (q (ReplayFast.packedGroup 6 0x57e5b7802f066a00bc5b1814f04a214a45b4822105622d7c4ca81a116de2d843f585cb052611c45b282a501a2034c4d88631196e2dfc65c831f06d2057c4ee8c8e82bf2d7c5b286690fd62dbc2398b190efe057a239c5990a610da6334899510d50cd65b88b1913ba2dc45b2868b0efd0946017847316de00bc0a78b6304a20da419a4473936a2d9219acb5f10622d943348b69132a06845b0837d13621284107861316da0f8c152847316c217bc4d2833488e70a4c11485eb112e0c7c668436996d209440a78b63034200bc2948b6516be19a45b0837d0cfa2dbc592899516d226c41b485ef0f6611cc64f820f0c262db41f1853d054a1df4149889701750da65af899516c226c4334837d0cfa2dbc59289ff066a1ce439b89ab1342327c30983e3131e29c4419836888e71ce43bd87d486d3221425186be866b2d8433e8b2513fe195c39b85430636221449f42519a2a053e5b7814f16e227740178b1916ca2bec33f422f88e60a4c3c08552829f0da45b58b6916c606845b7802f0a52172c0a7829b1092031401f8d2506ae2d84114822b16ca17bc0f281f1164a19f419a8219166631644e380011512269467f8c36829f2dbc4e3814e83231044664414f86d22da42e58b6303422dbc11782b1044211c41498b6116ca0a945af866916d6261c20883ff064a203c1f186e500860d8c62c85090322150c3f3814e845f2d94294802f16c60da41178b690b962d845af888d130e19a45b78b250cfa279c39c877b13fe1bbc12885ef0a86259c192422f805e0da42948b610cfa2d7c446866916de2c945b5898708220ffc4d289e706d62db407d87390ef602d41ce8c3718461bbc12888470a8608bc65d436996d6333401f8b6916c620f415881a116de00bc5b089a516da25d41218989116e0d841b48c590a12326c53c8b6516d62e6c2948b0716c226945b7894f0cfa2ecc31f87390ef61c9c17e8c23140e088c3f38917136e1ee43644ccd805e2d7c3f58b60907b2dbc4e3883c986f27fc3278739023207aa41ec02f16c22d9467f867d134a2dbc592852912ea25bc5d987390ef6308c4ff8c37148a211c41e8320999726945824cbd9f162dbc7bc84f1198522963b988a4993f22ac64f81ea8d1b265454d868c893b12742ef4cbb96be140454a868d90661a32280c50116bd25e64c188ad12f1279e4c389e6993731644e384d894570cb46684a29993630d2241ca2b145227fa23ec47d09062e3e0eb8b8f03a9095e12b84e897ff2ffc2744c9b952e1d5c3ac88ab1a2d325641f8d088583172c1604c0396e209645d54bd7906211245d54b57886e090a0d4c29b0352266a57ec6231c05051e0a38924809301241f04ad7866a0212538c5430a7925761888ccc929722b44e88944805f00bc5b6436f9a4634841b78140805f00bc2908b62927b2dac01f84250a1a0d8246fc6df141915ee07b8b2e82a3074c5608150839f1b7c0e745078bca224220fc5070af6107c15185da84eb09d42a348918ef22bf2447c19f1929202e33b8b56834722b444b82c11306068c05d8809960e29c23dbc7570bca22ac46f47b382ce1edc3d986ee8d5b1fd4425820a8b37172c3388afb16e1163654b887d0e4e28420afcb6515f61634356815f02ca166a3e2cb2716361ed23e0cc0316c9099e0d08267129500be01788ad0a52333c5b747b596e20e9c635477d996e04d45d1472b960e1c22392c005182d1c263a781d90dbe281a37fcb6913720d5c06085ea8de722443e346bd8e5a15c234fc19f1971198640585828baf1f14113807e8a632dc411085cb18d511ae5cf8b5d0b662e4c3b98cd4887f2a2c4b88c591a15053e3968582805f2dbc5b28c41005e2db206fc04f020100be5b5814f16be037c20e803f16de14a41b08c59138e2a240a78b6b16be037c20e8529005e00fc1b08c5916de271c5458b65169e19843be8b6087e720fc40442d1840632f215bcb931f29037e06f8b6f138e00bc0a78b6b16be00fc5b28757056e2d82160c42b065e32ca15bc52919fe2ecc5458c591a1d053e5b28669005e20745b887790a522c1c12d813f05822d94017881d0cd22c1c09f87270ef2096c5b88529056e172c5b789c7103a1de464d86a90f6a09a40a78b4f15150b061f982c116de271c40e877905a21a845a7814f15150b065b68987160e19a440e8b6b08560cbc65982c087e72d9440e8669160e04fc39380ff17661f845b042d1980e1ed435442b781fe2ecc3f08b60805f2dbc5b28c41005d06b6062803f11b6079410c40e996d60cbc07481ad017708ac11485eb16fe02ea0a8c2a5027d00be01780de829f2c1c4fe83ee81bf2d945b789c7016a14a45b08cff176630d205ac77b197500be5b88b69005e02d406f8c9901d22db208dce9b16d62db47578625194d03a65b5822904560cd41d38509199617ac5bf8cd081bf2d94311802f0ee23a6c6bf8a9d04aa1c942828dcd1bb61cc470882610e822dc45b482211bc637c47038e1d05b220d45b28bff09d2375c59f8e1905a23a8c75e8743146a102c3608f2917923f645b58eff1f5a2db4757893d0c4a14c477c8f0b0ec61c3c5cf85b30c562d7465f86fd0dea175c37987c30c0d02ee1808cd0816b00bc77f8e1116ca37345b88b690442378c5e4822904563f645b5877117fe13a46eb8b3f1c320b4405a833516ca37347088fd91bc6) (ReplayFast.packedGroup 6 0x2ecc01f85ff14a231140a78379072e0dd41ca8cc5039d1ee601f841d02051dc67528be28e772d8c0d6852116d91a3e5af89950f7118de5b2863716ca2dc457d852901762d8c28c8b6f16e21e4c58d8bf681772d8c05d852116d918de5b889b511de00ba315c429181d163605a8bb3186902ee5b78b65017602d40d68b6311e22ecc5b6851d1869006600d801889c730a4639401980320074493446b9da2102a146ccd9038332043118b64835b2e2c0a4414b96ca18dc0d640bb83822dac4c188ad0176138c43588f10295070605d8b6910d623bc5b885cb1c222d943118de31afe2a7412a8dcd1bb637c47038d1316c624ac05d886b1b26366c6828dd7167e338454987710f8623647528a3500161cec1718ebd0e86102c27181c10a422db20e0cf2911de3f644718eff1f5a2dbc7c584f1138e2db45fc89f30de2046c7858cbf0ec61c3c23541ad8c46320205dcb63017614845b6414b952e21f44a2868f022e1522074c201169102ee64a8b6f02962dbc7088b63125635fc63785d91a0a378c54e82551bba37c44858d13192a1f0c6278ce1152623647528a3500161cc41718ebd0e86102c5b288ef1fb2238c77f8b8b1f5a18ac4b689c7160e333c5458e9b18b217740d68b5f0cd20a3462c8b7116d20684500813f054a2db428a852701d202ec3fc87b5051e07942c383ff1692070424985da851b3de45b6862519f61bc478587630e1e0b8465e82f7023632fa0a5cb6b115a2d9461589c7160e222454b887d0d1e045c126877b0296163452487e702ce199c36440bb96d20a4414680d3017518ae5b78e1116c624ac6bf8c6f0bb234146f18a9d04aa37746f8890b1a2632543e18c4f19c22a4c46c8ea5146a002c39882e31d7a1d0c20588ef1fb2238c77f8b8b1f5a3ca44e38bf90de23c2c3b1870f173e16cc3158b5d197e046c4568944992b2e2c5b181490a422db246dcb69018a236a0d6cb69034206b2637c2411a19025661580950499319e2e488ef16e12e865d0868e817708a411583850175319619f8cd08f731ee41264c5380ae0f5a125c24b0446311a61bc04d0201308e43d891c980b375c59f4bf996da3abc3128d1a87670cfc1d948d99bc623625f1ceb714492f6e65f8b5c85bb19cc3ed425d85ba09725eac81d102515de2cc83010aed1b86370862292470b6417148ff91fe2aec4914bb99e3a0bda5cbccbf05ed2e46779870f1e0e0b8465e8ce905ed2c9e5498eba95eb3c7c17b44418a6e1102575c9a716452b4660287da959b2bdc45447fd83d61ff453cc727140d29c65858af7169924d65c5893494a717ac14d82948aeb1de40b38574944f177c57e4a1d90ea2b321e6c77902ce1ec2172c72d07990b5616a82e4858b2db47578625058927862cc8c6e93572cfc67049a19a46305c690449f96be2654309815e892f127c24b856a931f2fa42b6425396ca1e0c40e825292cf09042e9495f9da2141246fc3a711bd254618f83228f1f2da40d08a528287348c0a18d208e4327543c787210e66319249cc77914a924d65b681490a422d8a46fc5950ad523665b28dcd0c46289a435c4e310d504265c9870705e9030e08481030676030a454c9c915b922463788cd6911b3c347904887934a25d2435cb6d029214845b147f79f3a2b947cf4741963a26ea39fcbd515e90ece1d9895e8027004c0078ad08e3f08a40098c668df703cc07d8be28def22a407d8bf88af7208c3fb40ef81de15ea360c9e10f061c7a171c73f05c5098613082e2885b1cfc3a042dd885a0b7216ac42d05a9102e20586c08de3102c77c450588163bda15ec2bd0a09095612a850485b3387c16c44e99b6213a22cfc59f16de2c9a0d8c6fb0de21bdc37c81b1101920f646c8b5e90672694629482991222da2194c0f306510fce1f98b68900f34245b447b9900e2d7a1e8c3d116bd1ece0878b908efb03cc50e473580222e5a377cbdb16e11a7e22381a509ee264a34bcc9516d11a2e4788cfe8cff115c34f441f8b6e107a05ac9cd01690df632e837c8c7f1a5c5af455398462dba094c1250251136662c84d8878f0f1c5b7447391ea20a2238cbb916c104be3c789cd0e7204ba0b1c6df02c50ad613182b48567015415942af80aa0aba1dacb1f0f41055e0ab88df14ed0d862508c9e8283348c690872502810bfe592873912a1068e5b78a4b0e6a308a0a4c14916de14a44568cce829f0a9414d86a082932dbc4e38b6516de2dac0a4803f16da0bfc20e836118b2053c01785291516068a17fcb6d16d6052401f83b505fe2d9221fc8870bc90ed6294843e85ff2dbc0a7802f0347253c5a780b5176505265b2802f029e2dbc294814916be221c44685e5150105265b281a302910be62c48c0e83472d7c0a7881d0cd200bc4b288b3116a0c943528785024a0be20a4cb5f029e00bc07f82ff16ca268c4ce8b5f130e2dbc2948669197622d4459878516de308c0d1826917662d3c0a48c44834724d40d14335876a0cd21b4c77910250cd618f8b7f0d3d08be70186e0834724e435f415f95d62d7a0a7cb6f005e2da45b181a1029e057c14d81a3056208bc5b48849066908be5b88b1913ba08bc62141a3805e068c4da8b64866b09445b041f1952e21f450341a3829e00bc0af8b6316c22da40d082510b962d94692878116de0a6c0628bb70fea236c0f881a316d909464c189a512e9))) (q (q (ReplayFast.packedGroup 6 0x2a0c2948c5918a2328c0e846cf96d21e043ac8ce30c921aac0808b5f008200fc1668b6b0d9e2f424b6c21d16d2102420785d716ca1e041fd8411116e07a403f896d0eb2338c32486ab02022d7c020803f059a2dac3678bd092db089410d8b6916c60f144b2c6750c8a2db22ebc5d716e117ee1a18b6c837f06fc574452b8bf614aa016c391005a0e1a0dac9d103690df61be8b6916be25b445a88b31a0e2d82174c09305d10df65af837d0cd22d921becb6d12ca25b41be8bb304361f1c48d83a486fb2d845af896d06fa2d92691c9c915f208ea48dc87f12362c1c5b24a27944e2da25f8cbf105ed25765b6895d06220e42690c38703e6028403d87c6995f0bf45dd4c15936e082a426cb6f109a17825ddcb6d071e2e6c1c84435953210d25bbcb6d116e26d45bb4a8596de12bc5dd84aa9463113c43344bf9ef23dfc25f47338f0e2be434444bf96de3e2c2788a3083ef0d0c5b6413d897e2d9209cc04b03ed04de09c813d026e12da38ec17703d118be399871c897f198c317424f91c6332a036c4bf03f6012c657406380da018c127402b83f600ac0f946498c9230542a348a191422a1268fcbbd03e9347654b803f16d5346e27d8cf48c8310dc21586409a2f2bdc66a4d0f8e5e2be45064bef96e20e9c2984bc196da10ac1404b0d918a1de43f8453596da10dc29a8b9b071d2b665f784a495972dbc2cb8b0c9557167c58e856a93db1e5c4f64a7b96be26344d8430796de0c1c0f6485585be33823e6cf1f16b91826508826309761382055c787159500c60188b64814b2df421e8a630c0100c65b68b6311de02ac01885c916d21e1c2e38afb014902ae56a80310b92171c5b08b690f0e25bc53f83f2814b2ba453d896e806300c44e88b848063147442a855f0aa217245f5803117d62d841988a0111de3102018cb6b01562b646878b61014a130415289dd140224f46068609131210dc5b78a010622296c3238053009a00c2055cd1710aa17242af855117d62d8428e81a510fe2da43c387bb134e267c26082a51036207c3e68b6910360a940d2887f015600e410281d315f22f023e6c201181a1f3421e8af915551f360d287cc955730445078aab03ad2f0627e8ccc815702945b481ed086e30cc1888b6f16362f02052c0ab014a270a68bc85516be343e43f8b3b91de2cea42acb6d1a1e261c42a8b5e97f70f145fd485591de2cf442a4d0f91de2d842e48b69107e17245b487870b8e25c453f86d483af1b7c39781d695872be447d8ac29a172da440a88390d5130e641f89fe91ab05a40b148d397b20e2221ccb6b10fa2dac54b843887770eec450cc3915051a9627b88a08b5b2dc42ca87a70add097e46a88d304bd01ae23385ac80d30a9414d86a480bb01a402e83dc80bf01ac02f83dc98ef2ecc63b44e796d20a6c2734d0983d20e1467fc1b31739327e5b181a1193d30a638c8b631b26366c6144cf39bae37cc4854bcd96ca20b45e64ce996be19a44c3832499c70a943c0826d0d411f3627b87cc99b710ac66cc311186505165af8b6b007e01940a24afd954e27445d442df98f61c646cd8d051bb20b7c57e8b6499af12ec1e340b79f4a1c5405b4b518bca2d4266acb7111de19c2666c20500721c22464c72711911b860868619060519562d286e0825b04b432a481991e22062645c7790f5d2abe3a78aaf19151a165b88b190d093326102804b097d20de5b7883709c12c064c28b0093d713ec4f54cc591561df40f548d5918a235412f4cbf96d62aa45d04307896e0c1c25743a18856012c0288285154d0e7e1d0839e9977260c267897086c30c541b049c591c627121b4c83f06d1319602881e8874b0e946324a1d872a2872566c8ef159932e62368752882b10ac1d38414995f05c40f64c9f981e07ea44cc2bf17c50aa61548898943b0c141c849cb9396287237ccd230df23482440c88116d5218e5b5899510c62daa60dcb07183510d63f38a0d13e210d264dcb710f0e0dca60dcaa91835114e5d984528ceb2dc43c38afb0ce9016e2ce831100b517360dc85cd09d93256025838a975b2dc43c38bac98e707b417e804b072531be3a88b6116ca206c3bc8c6e882b02fc20e841498df20fc4094c55934a1902627c315195d23364668b6a985324ac6824c0d96de165462a4b5b96b63e725fbcbb312f5183630681ea96f716445bd43b59dea3de465f8f0716ba3c8c5cf82e10769280621b851d16de28041404be38b220efa5c5c0550c9d2cfe58387fc944f206c3c286a094032dbc028804b0b2a0c440098c550a6a0c0441949b589f617d22f4c83f0bd124f65b78595002524865b78173097224821cdc04b07362cd246cc42b082921ae3c3881b0d411f3e6e68dd7144e2d9239dcf8b092e3e3233ac675187619c2355c81d0d4118ee70182d88c6f080402441838f9e07a20a4c43712e502ee35f8c0d0305025604a8b8b16c62db429088e3029102565c580950a5202ec5b1802f16da148431b8b6f18b2271c4788b4f151118de5b18b6d0a422dbc5c5809518b214a44e38a8a86f3179405a81ea86eb1ffc540414f81fa1cb41e640958a5202ec0a7873b17162d8c5b6852116de2d7c5b28669103a094c47880950b19073e5af86190dca1aaa0a7cb8b16c62db42908b6f138e149c31b873b11e614a405d88e311da23c42f2863b186a2dac49e88b7116a) (ReplayFast.packedGroup 6 0xa46688b6f0a72086c5d984f711411ec63c880c51a2a14245b547918f222d945b888ef0cea00a45b74791818a2d84143828316da09bc13f80c1017a1e443d88b6116ca01123d8c1a904791e465b58c43130634544798b6d0ada2d94022879103a2010421c479182ba123c66947298cd20c9233cc679107e2c943c881548bab364c5b18b5f19ee1bac2ea45a98a522cd201cc1ed0f3e00e410c451791c22dba14fc29f0529111622f8b6e87fb0ff44c48970884323bc56f4355899e25ca19dc95304150c9e5b7851708b2180211ecb7f03d20c040e2c2ef19a106ae2ca8326831f165422241478efe2dac4568b6b13062be44778b6b10c62d7c1aa87b110fa1cbc4e88a1111122e84466818f035605941058667028d06ae43e8af90e5e274450888ef038a0cec5af81ab047a064c0cb842112f108f62d4894683572be411e887d0e5e2744508818f11de0714333820b14c206ac5be8af913a21cbc43e8a11031e1ca410547b193a22ba458b4355988603145b4881b0ea22a1a0e2c1ab124a1ec40e2819706a90f1e0bb83c68c2b185465f4a5f938e227a4ffcc3917ea27fa51bc8ad146d28f606080350e1507f65b181fb173607f2513cb690ea228dc45988b5144d28de3a888a0943b2dc42c98b710b8208842b94a139a2a3abc74d8c7493db2d8433e89a5107e195a4f3c79316a902ee05d8b6e808f0194023882493b32d946e68c04868b27441a249b5834233d235bcb070fca254c52f86b69323238c4bc471b96ca37341a5cde30c462bba1a2caf906890d261a583490e3605dc228498f957a0ef24b6cb710bd62302002c0050f3d25965b2866314b1253632385f490a729240b3445183d2114407241db840205840ed437b8d220dec429494b9f1628647c6493996d6260c5d048e9993214a42f448df947a07b22d7cb7113a216ba460cb71131e153a3e8c17f02f61f4245ec25304990ba65af8987103a19a4174864286330c6431f886b80862daa42ac58716f521162cc8560907b05841008b8e8f7b2dc44d48baa8f730894113864683ef07dc5e0465b988623bc2348467017e2bdc22c8b6f0ace20c4018865b15b9126e152881d09350af615e8da504aa2a746bf8bc31b4d0aae5b5804305550ab65af804105591d6e5608a07160e2d92011cb4f004501b60368b628e8320fc64546558caa2d9220ac32f0829060e14281828e3f238c4f340e781ce2d7a317c79317e50b7e466899081ef03dc31742d785ae0b7a385c01119fd1bde40e8b648dc30b5c42a46cf96a22da2355c0fd0dc1053e089814e8aeb15d45b2468991c6332a33dc8fb0e8119262e58cb28bf72c1c65445e999922d8a02dc52100b5175e50e8b6c8b431ee45af452b8bd22d82207c33113690e6e1cd8b6c87f7210c57543f591be2dc21d9c83f12710ea64738ae2870714a455b438188c6089453b434596e21a246188670867f19245b442a7875e08ac05e807884b324144f6421d95a21f62035c3ad00d507e61a288bc83eb11841d941bf91d219ea0ddc8e91959067e007871e833303cc37b407d96d20884153407597622dc2009c01316d60cbc5b6404f96c6068451b40238eb217943ab824d1299004e5b0804f0bf62d8c2078409082222dc009807d009e2d8c207841103322db42fd8013067e0d1401181e9116e2d8c4ee88ef00ea19fc64d8b6483332da40d08c5680fb2dc464785990a9e271c54b8b0b033222845b687570eb20cbc03e419996d2276462b407d952e271c4c1807c81f301dc5b2407d849a21f41658a4b11fd01de40b8a7b10d101d64ee8433199e2bdc3ac82cb1426285437d8c0880e32ac44224023804617ec45b8013009e2d8c20784090822024403b833b00e2004c20187570eb20f1410a89dd049e1edc13189e119362d92038c8a100e20ac414a879b054a2d7c5b283a911822cea038c9dd11422a040cc8a9b15662f44477899f16ca1e1c3dd852a804f0c94152883c804723bc011859f0b322eb45b240238bf622dc5b1801313ba068464c819f15022db410f8bd1133e23bc12784090806009c19f80230122167452d8bd080472acc29488a1153606645de8c7104c60e04011878716c9008e5b187bd0a8e07d441d817f08762df40df86b88027013c2fd8b63081e102420888b716de004c011807116d21d6c5b185fb16de004c45b84110812103c0278433004501c645b81bb0865008e2ce8b710ad620c454b8a830eb63132009cb6f0b3a013c2fd8b63081e102420888b718ae01c4011807d00e217ec207804f16c6104462b801301f2240c45b824f17a2269c5b6832f070627445b5898310fa10cc4a58a970f6e1a6c0c382b5033a168455f8ab6802710445b185fb009e103c62b807100ea2dbc2ce8409116e0fd45e88a5b16da02441c1821f0026329203ecb710ad6153c3d38831161608540488077152e0cec54185e511da1c2a03ac8b70eb210ca038c40308122d8c5b7817b0b3a2db41888521094e0e240fc808f049e0122027c04f068a2db2027c04f067e2db2027cb610812103c2eb85fb043a2da45b2878116c622dc12c804f03d201fc10d807d00ea01c411283fb044a086c027807f16c61d641e2896487f7338c3de86ab10d62d7c1fd8c5113ba19145b643fb96c60f144b24259916e08745b48409081e175c4b6821508220fec5b282270d9e096464d4c519502)) (q (ReplayFast.packedGroup 6 0x2d8204fc73716de292c4e386b8812f04ec13f8287013a025c04f8b5f0cfa20fc3f5811302aa1e4c1fa413b96de025c33e8b250e6e30e45b24113813e2d7c13f8287013a1fac58e83f4813f025c0728287050609fc13c80c1018a02f45b089a513da14ac08980550cfa027c5b78b250e6e27fc5b2411383d21c845b1800100aa20fc4d2822d021e03f409d867d107e044c07e8a4b138e186c33c8b250e6e2ecc3e984450fd20f3c3f6819514ce160a09dcb6f061a14840f9817f048622dc45688b5071a0abc5b588f914a20bf431a8887043a04ec164869d032a1fa4386409f96c605dc29081f2812f0e045af80c516c2025c2ba802916dd025e072809718b2027c1c0802916bd027e5b78a4b138e160c3968b64812f2dc4137827f05060a1c072809d07022d7c06280bd16da054c5b089a511c625bc45b888713123154060810f01fa025c5b888b716d629b454c80dd1a3a1a9467a86df06ca21fc3198397013e28245858573143a176c2c48c0f16c5025e04b8b7101ca0a1c13f8b0b0ae6165c5b789c71842292c505872d16c9025e04b8a4b138e28343968b64812f2dbc191859709be21fc04b82f90a71137e5af898916d600fc1b142f9962a2c2453b409f96e203f4525806f16de2b2c542809f0645068e26f86a482a714a45b6838116be2d84062876f02a622b462a88fd1451054e0728b6d0ede0e045af80c50a522d844d2809d050e0a0c13f827904de054c5b6852116c5054e5b789c703461e445b789c716da14a4525855302fe07f45b1815303461dbc5b0878d16be22dc45a88f9110e262417c8a6f0b050be62938b6b16e214a426c8a8901ba1a9468e887f06ca035c1cb8b0b0ae6176c17c479192de2a043ac88f88f1b15d45b7852116c515d64d288fb158e2b0c5b2438187021fac5b043818f1a044c07e809d050e0a0c13f80d3070227445b288fb0fc10e065b8879107021b7c57685748fc32be45c1479192a22dc23c6cb6f138e1e3458c88fb01562d923c6cb610fd62dc404e828704fe0c5a3b7c51d16c5126641884db09311dae5b682fd0a42325446f476980f607ca3a5c5e50d091bce26b82ae8d4b316468e8362813b02745b2468780aa14a40f94621941e302c505409d813a1de2222c973185e25c20c3c72f0edd027604e886116c102760c38b5f018a030405e8445068a1e9c5b782830c421a145b5803f16c22694137868718b2037403980a30a7202741b188e316511a1e072818716be031406080bd088a0d143d38b6f106218845418a8917662e343938a170b051a164568a97114118865b089a50eae1d644308b46888b14dc4188b710d0a23ec22243198eae02d20c3cb6107662d840c387570e3d074627e84fb04762daa047c0c5050609bc18c808f03a202745ee461b9642210c55986868b572c1c4f88c5b0b0515ee02a8d20868b0d145b840e581ca1de45b2445196da0cbc65740e588a2034c07280d116fe031407f8b7088a32d84072845116e2115422b8539119a2d92051c0a3004a07a2228c0e510622d9407f80c1017a2dfc64d40ff96ca23bc57d82e881cb2d845b6828304de11445b580e50af603fc5af80bd070a266c5b2804481ff22dc5b2881d01fe03bc47685e506d115ee20880e488a30394208845116d915de331863e898b198c105445181ca22dc228898312e223b447885e488a32d8407284c5068215dc01288b7050e0a0c13f8a39167a0ec447688f111e62d943bc856b107e0ecc3a5859f16be02f429c845104361a940bf824d008227fc36282cc898b131407288b7152e22822bbc0e5116e090a28dca9f146d131e1e28ac8898b2d84072841116de22dc27a80e508222dbc45b802916be263426384c50bca0ecc5b244f596e20a1c13f80290b2a2d7c5a9856a891713d44c940e789ea14742764081811202040fe408f8632039a043c08f010e07f21d2c0430ed2074209ccb63040a04e20c3c65d166d03960728b6082bb128462240e58af61e44143828304fe09bc47080d301ca05745b28b63111e1f1c5af8b63111e0cd460e8577074a122c0c343a58f1a2dac28d85aa830f0e945b6415d850e0394470827f191d039647082870af61e445af827f16ca2074072859f0f8a1ed45b78c1d13ce2b543b587590eae1f8437940e58f222d7c129883f0f222d7c1438b650ef22074334862111260a0c13f826f10be0574072817f048a061c5b5876b16de254c5a68b0b027e261c30d485f8f222d7c2bd828711c22d943bc881d0cd20344069827f04de1f1c000894710be127c1e881eb0b8623dc5a68b0b027e2d8c36f848d0f49254e40e862f11ea31023b5c5e316c5186e1f1876b14d5061e5af8669103a265442f849f1362186c4558a6b03d6082c62c887105be2aec0c38473169a2c2c48c494796d608f45b6402798c6009c5b548e18f222d94466cb5f130e20740af83690d16045c431c75718ed186e1e8861b03a1184e3098bae80eb2dc44ee80748af72dc42bd878716c915ee5b8879116be261c477886306fa25ec5b0857b050609bc4668b5f16e2307428481d10086057c5b248cd96d62d945af849f1806190c35a8c0690c71e445b88b5f0af630744c3828304de310c5b5850903a2010c0af8b648af715ec5b047b1861614d22bdc79116be2dc42bd47918f220a1c13f8c5916da1ec447988ef11da23c42b685e50916) (ReplayFast.packedGroup 6 0x94a122c3e11866094c12280250f4d0e065b882ff88c61e9c051802180420e1a129c8310ddd09165b6831116c62eec29080af005a16ec0f64181804227d20becb6d071e0e2429483ce825720643fe40879072204a03dc12b010e2c6c03d8b5f018a15da03dc12b010e01ec5b28b611636272405583b3030205f20c2c25916c105f648285e4813b02745af412f84022a9a095cd93057a002c0c28c7b18523774398809716be00a47c58b61018a3ca405e80c11fb2039404384f100f63bfc7bc828716da3abc1298fad048a2dac74d8625025e09e4141828701ca025c03d8087030a2d7c062827f018202f40148f8b04a6091474d8b6b138e3eb46868b6119f23f645b884f11dfe3de42cc82ff013e153c5858b650702132c0be812a87033abc5b686251b260af40058c7b185237743988dcd19e610b43a38b651e522d8c6bf87c3125605c43e782d9106a3aec768840b11222fe4751865502821b045d98242825f378c6f8890b085a1d1c09787c301060b6441a8ebb1da2102c4488bf90e363a8a097c9c707aa04bc26542ff96c22d943454245915a090a097c12f146628b41228bb284a72db45b88b630a6e103c5b588ad048506165b182ff16da14741c08b71010e01ec0728287050609fc12980d301a203142088537174e13b45858c59138e114c0c28c8284a7094c05d44718cd21aba229cb650ef220744c38b070cd2190c0498c9687032dc41d388f3130e25d217fcb7105fe0e9c26f42ff85fe14a4043838116d622b466743d192520fb4673879f007a2d240e986df19dd0e065b0826f01ca021c1c080c5138e2d8c5b28b0700ed0e0612980ba85ff0bfc7ec828704fe0f445a68ab516163bac6f18fad010e364c15e800b00f6098c04b8eff01ca3de41438b611a1a09046148b6d1d5e37743988df11216114c5b58e9b0c4a10b43a3846d08e203141c044718baa020c16c88351d763b442828f0b0ec611c4215832f070e00b402a871b155a3a8c3728bf9172111c64668b6488a7271c1658a15115a333a1e8c08708a6039404389c707a211c41658b0716c911c60628b6101ca021c4e38b6304de2dac5b28b0700ed114e05d831916c90f465b0883f010e01ec14182790312292c2a1850b0af601543b442ff96e20a1c13f83d108c611843e382530175021e5b7802916be0a1c13f82ff07a223bc17f807b04c62d8c13f8287012e2dbc0148b5f07a2274452b84e108a60a0c13c832316da2d8c2158521010e04e4553445384fe0a1c5b7802916be0bfc1e8802908a62d7a1e8cb7107ea16542b5898711e625d217fcb6f00520bfc5b7802916be01ec1e88b6f01a2034c3d38c3c87a32d84268817d04b22d9217fcb7108c611843e383d080f72d8403d8b6f05fe11c406980d10f4e30f22a9c055116e0c442158521070d11c6238807b16de00a45af84d111662d9412cc81d0c5e197412c44d189a225bc48185e507662d92238c07b16de00a417f8b7108c611843e383d196be094c05d4153931223bc4ba40f996be261c40e88170cd226c458387e707a230440e88c5e80f701ec5b040bb8486261c45a824d12e9027e1218b73060101ee03d82430bb62d92047c8f3176901ee0478279159a2dc455980e505fe20c407c80d101a61e9c0628b5f0506027c03d8a490d7205fc0a98471155a1ba45b286b714ce16aa03dc83f0a5203145af828304f2150c285857b00f61a1a047c0c516be03e417f883101a22b345b880d30f4e1afc5258a490a861acc0bf82790a6e0a0c2a9805503e6023c3618739017619dc08e864a811f03145af8a4b1492150c2a988310cae20143fd83d5186a136445b808f0d4e1994319464b96be150c3538bb306e918ce08e87e68177265c3f380ba81f32b3413f8b710c660e9c2cf8b891616031407280f90c6603145b18acd16e20bfc13f83a70b3e2e24585883101ca09bc03b8b6481f303e45b5407796be207403b898702be19a467486310126010c3f381130b5621fc62c81908c67090c5b285db8d160c645d94597915a333a1eaca9907a915ee5b6828304f20344215821f0af62ab22bbcaf711de2b1c4dd445391de114a2bacaf705950a2654b82888ae721fc089455396c2192c41f44df91e6114e4c38974879f22dc1988c34831f063c5b842ff85fe0e065b28243116622d43c28ca506fa2dbc5b0831917661a2a174cb6516be22f4174437d84fe0a1c5388b650052165417480ff11e615aa191c3a707562f2a186c0b318e50bfe0628b5f16c20df44c3897b11e223b42f283b316c905c60b8820103f90be636f87a4843b070c36c41fb91e2170a0e1c1750f52070c0fd41ff862e2dc204ecd230dc602720d6c60f10d1068e68e8c5903462daa09dc04b040a07fa096c03d040a074a095c5e5138e2a6439784cb15122f3c5068bb3142e1e14489411381ae2b845078c590f49027640e8576812f238c0898097013a0a1c141827f04f22d844f6883f0cfa269429589b700aa0c6c10e8b5f05f22c9449f802914e2221409d820b05fe1f74095812d02fe28cc48e81f308a606b217cc27f050e027404b821d16be00a45b741ad90fe06b210ec8e3043a29c44a142c994fa0eca0cac823032904ee5b0867d107e04ea10ecb610a8627b20cac75110250556088810d10d1054e5b78687138e1afa09dc9ed134a04cc60a41138ef22d9204bcb6d012e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8a13cc779107e1fd2075c24d130e03aa138c88b11fd00765b58b8f003a0752137c2bf0049091621282a3173108c628f84bc843b148404b40f996be03e408e864c83e72a0c45b809682e322cc45a8b69169e05c45b0403783d200dc68441cf8f2e170a0c0ca45046105c65b48a5107e5055619c85c709d9043619881b901cd03f65b88c9b1876328207cc9af0a7903a63d88b6c81cb2d7c373882b0e51038e393881081b3003c2a340d596e2239c5d640c79a3e07ca05bceaf16da19243a38cab106902c67ca80b6813307a432380330e15025e5b6842b04e101ee5d78b6a80ef2db41858341070d00b66798d1280572d8c0d08170803b29a45af4015891a1244616400f96ca00ac00a80e5001e2dbc13f8287005a00ac40e800f16de007407e810d0632261c3348093018a2d84325860b060500b65b58a9700590076015801d0cc6207452c401d80ee09bc141801d18b200ac36f83a501ba261c0af407781ca003c5b787e7050e09fc00a8077138e2824015881d0cd221ec1e6401d81ca003c5b789c7050e09fc00a80770162025c0078b6f138e0a1c13f801500ee00ac40e828304de01ec13c82230222198c00e8b630132020200ec2fd018e2d8c025801d044604e43cf803d0a52019c54580e30e02258419240c784460bf404b800f16de2d8c015807b086e07b418284510a6a22dc45087590eae2cba058c7e70c422834396887b0415026639783cc812f0a1c00a8b63081e003c5b7801500560a1c0728b6b152e09fc016407796162be45a6402d96d60f04538887d11da16c4095402b802a003c5b780e5012e3bfc141827f04de09e41438b5f19f203140608f2916c23434757802b005a3f645a68b0b18de2d8c28e8b77081e04e45b58a9710fa260c60c8cf111021b7c67387a5043a20fc5b288cb0ef21fd403b408390fa260c46588fe80ef31ec38c825500162ffc6ee87311b9a33cc4ec82d905c62d943118de31afe2dbc2788f8b1ef22d8c6c987c31256103c38d8b6b1d322a4c7518c470c923adc51a8cfb08161bc43a98f0b16f20554790877313422e7c2e78b1f0dea3e5437e8bdb097d00b65af80c5005600541438c4316d6103c5b1402b96be03145b0801501ca003c5b780971dfe0a0c13f826f04f20a1c0168c7b0e3209540058b5f1852377439880c51f5a3ca40078b6f01ca025c77f802b001e2b345b7402b96e216646f18df1121600ac5b0804516c900ae3e1808300a600aa016cacd18f62dbc7d68eaf1fb215ac77588f300a62dac74d802d008a2d92016c6250e3209540058c291bba1cc45b18b6f138e3ca47bc87c30102376404d8605085a1d1c236875316f232f45cf8f211e1614147688a130f9e0b62015c2d91fb22dbc75784f11f163de45b58e9b0c4a10b43a388351d763b4420588910e362e5200acb6316c20a1c015802d16d63a6c13c8097002a3f6400780e5050609bc04c8fad00ee03147948b4517fe3abc77587c3010218946bf8a9d04aa002c6ee87311bb21814216874708da20c45b78f791dfe026c3a98b79197a2e7c7908f0b0a0a3b4475d88350f9e0b62040c08101d101de0168831001e2dac5b780e504de01dc5b2409b9e263c544948a4315b6000c1e84077960e01dc4664099802a2dc423384690a721f1c4668b64805b2d94015801516e200b423384690a722d8441880e5001e2dbc141826f01f100b6456802d16c9014e68a88f111da1d2a016c00f16de0c6401680c50d0a1d6463c402d96be26540078b6f16be039440e8b61039e18c465b402b96c201145b240258a4e2f8a00bc17116c500560078acd16dd003e007852116c5003e5b1802b062201ec21b828304f2003c208840d005a0e445b085bb1065003e0078011002a00a461e80170136035200bc097001e005c0088015062201ec21b828304f20eb423081b7186602640bd802500b500ae2ca859f0b5e2d92012c5bb00562a9a010c01700222dc42308312801f025c014831101ca01ec21b828304fe09e4143818116c614841228b710b2a014c010800f02ee118c0cf81fd09622d341fa84f50102293406480c701aa22dc06c839109aa02c42694021886e07a40128020848b2b340c0c029050e09fc122818116e22d7c2ca856b17c222d4459852306fa2dc20c0c245012e00a45af807b086e0a0c1378279050e06040128b6313a22d841488657120609645b246578622295c42680530e3906061228097062201ec21b8b630a42274432b80530bc205dc0c081e88caf167c2ca873316c902ae4e480aa8c971a2c4c38c768c931d0c7578eba869734341208bff0f860d2a319c99f161918be0f4830119b9174e63d85d2829f20743348b07029d17561808aa68b5709341e04581849a24d22bdc2210d5115de4eb81ec8a17366c682434b96ca37343e78ce10696088470743178b8e0c5a26fca8311421192268c8f3074e25c2023c1030152011a229c2210f1d0f562df8898879f29d45af42918f021e4c148438f8206019455742fb85f6160207fcb650f0e192407f438196d220fc354434d96de148449e41658e5a05943f987ef14ce283217fcdf11c0d094e5b683110b2a014c17f41a3952e068a122cb6f048a2db42908b62848b01ec04b828304f220c45b782450b3e309c2ca834d16e22be45b2424596de2db4188843700a60e0421b8b6f16da0c4402982450aca) (q (ReplayFast.packedGroup 6 0x23d42bd4199849a2c12088c6f101762d82087c2b10536003c1108294814f28e432d8b7680ef2db4087851d01fe26543258b6f0de2207402a811100ee03fc5b782d907522dc43a1872880ef2d8405d842b03f201dc05386a90f021e1c18b8b71191e14dc65b809110fa2c1c4f183dc82232db408780ff132a192c5b786f1103a190c5b0880f0d6232dc33c863f086a1aa2087cb6f0de220743b786f10e962d8405d8b6f01fe2654325881d0b3209a41d388ad109207fc3548787191e153c65b8b0b199e043c08882cb0606285408a81990f091d2e3788b6f01fe2654325881d093e190c5b0880f0d6232dc31f8b710f0e27743a588128edf2dc43c389dd10262eac08c8757135102ee3a480ba8e971d5c3de463f893e1d2c334881d0b3209a43da81ff0f0e2bec2d188ef10261edc2f288830c7d1d2e456874a898f1d242634633928233b224ec49d0c9913164d3863287bf082c35683df0f650c0e40e84c5060518ce36286328ed31d5c409457b8bca204a221c1a1034e0cfa063c17f018d10d63c38b70866b07e419a42ab834a039a134c7810af506564e3843481ff03fc5b8826916da19a43bc8b6b0de220745ea8807032a046415582c1079d0aae08e82aa81ff2dbc07f878701f903fe37882690f0e20742218b6d16d60cbc21580fe8ec72f5408c874b8e922cba35dc3c515f222a21efc59f0b2509a6378874916c202ee05d89870d761b141ef8269022a31da058cf8b16de3de42788bfb163e1dcc7ec80b08e931e0c3ab8bd48e870d0c2e38a30838f071c58843b78b120eda39bc3430be91cce67d860a8e5b21f459f4729931a192c43e8b0711c62e8c18d8a9711951c7654b854915050b6645682d8860f2484183467b95f219ea38dcb270a091c6675186a48b3b33b424e436183760d8206fcb6f0b3a037a386c8ef18811c2e2ca84490d991a962ef86a48e032dc44d486748dfb23dc33a46f59b9a33aa225c59508960a0a379cb0711e209342a48a788de320fc5b0464b823e04741ef4043807e010c1e742ab855e32d4155452396e2272429142bb8de6189a14bc297025900be2948c01005d096e5b28b0704b60aec32586c887d727241f546ef91de2ba2282c95f145e1412373c4f710791b665b7844909c91b2e3ab8a82880722dc21b840312dd11c65b683890a422d8a033c2050096019a1efc81d08e1039e22780e687b30f645ef83de853f16e414f433d9d4a17720dec33d037a122a361c8f311de15aa360cef5194e260c74d44ab96de129c5f484aa8d7f171c4b746b996c2269441f8c128d6f2acc591463f96be1b2c340885d0c7d055627d81548d67165466c46af988e2dac3128b6c8d4f1a8c20546a58a0a1a8e7578eb683d30ccc0f446798d4619e45b28781044203f2351cb630d4620c415f8b3d10cd1a8e5b28c9b089e0afc5b18b3d10cd12465b5839509210d9e5b58a3f06cd1a76267886d03d517361a1851d0b990f762cc83a707b91a1e5b8859917dd19e65b7859d01be2d8a33bc5c9089e13b2332cb6d072e10a41c8465d8f0208841b98b648c3f23bc479818e82bb22d40ae8bb28a97187c43542758f0217bc13a44e98a9613a46c985d28caf0a944108c590e55031e0638b628c9b19345b2465599d6194e6c989668c9b3184311464b854a0be22c9cb0b15f2153a2c4c5890b2628fa324c20b0fce309230bc99f12fe25ea044cd1b01122b9a30acaa911ad0fae57b88ef15b90f963cf83e507d6303a25ec61516d510ee30b8b8a83cf174c67541e190fa260c34d41cd96ca19a45838bcc83970bc419540df897a2dba055c1e1039a072c0f3843b0155016602c80de848309042748d9312cd138e43e8b0709c60f02016c6530059134e00585c30e620bfc26941ad916206b230ccac516d5091e25f82468a0b3b4c282460b9da61bc2205ced30815181e76886f08bff2a4c32445df95263af22ecc8350c91095612a8dda8b8709546ee400b84aa002a2d7c7490bbd16963a486068b371d246ec454b98f617622a3cc7b0e31090612085d88387070c5b1437b8f160dea15ecaa9057907ce36b81f2813f0e9c04f41cf839e254a01cc1a100710d260d28348825304a45af408181022d8a073c33101cd122e223848a847b0e1411e42d785ae1952143c28716dd14f64778c40862f0c5c5b8445388a62da21eac52707a914d668b8b708a471ccc5b841c5865a07120a9c41d02a5023e1d3808e88432c0c5524333866628f207dc42116e103de07d80f6836b06d45b84107820e2d7a0e7c8f7039d147e2f7846f0ca113d647289ca87a31cbc32c42bd8e5e1f9c43e8b071421098627a8e111b260af4686824118520f446ee82611a26373467944f598de364c15e82571bba0f4427a825718f61f0c3e744f59246373467944d59352166a263c8ad098d025e5b6832f012d00b6398802c89a7344c130402d805a098225fc2410e3112f60bd8be485ff378c31182fe89230bc42ff44458eb2192a216c30b13e90f460058ddd0e61076e28481da879b31ec38c8255001637346ed8731085a30a467943b196d2085e41f880684272ecc5464211842e084410983e8874b0a9414d86a086fb16940e043398dbe306216cc98d0889011e02381610f4907fe41889dd03fd0afe47783b085232c1c5fe42878b2a152a141caa116e1021e3bc8815010d04a65b586190252) (ReplayFast.packedGroup 6 0xc6408f84c50331087e4c5842082b304640ac418392920af208ccb61000f01645af8007023106065b68b6f0b2a0e9c0e7842b069a0c44629821e82431f8c16e40d9973e3f646614059803a06045af803f16de00743c0805516da148402c89d513a62d8441f868b0e821eb42a48bb30bca083c1f9827501b2255c11582290bd604e41c2817d085a093c4718a4100ca0f6a02ccb6f16da148402a8097003a2d8402a878116be20fc3d6868b16de2db4290803f0b2a0d34188817d0586238c4438243131222dc5d98b4f02e201643938121187d06065b58a97130622b449c8881022a05643c482ad0c4e135c157415996d622b454b8939022a260c44082b30c6a17c41568c6e824319b43d3411f903e2a54580401d803a2dac5af815916c20b7c003411d95622a3c0c04007824204745b681830c52047c58380550ef21d0400383190d1620fc16c85db0f5a093443a877d09ea098c17c8b6d0bb618a418c824d05b21df413184f510ea000441f8121023a060c3bc87ad0d16047c0038741138e00fc5838055177e0e9c160832f082a0e041c382c708ba207c294859902260fec5228a47098a32c217cc243005e1474161402f849a271c01f8c77048625f44c289a7058610f40178113092a116a16fc159003a2dac5b0805516de2db41a686b902f905665b0815916be00745b5811885b31a2c1bc42c788860cfc35485e5004621d413186570c6e2eea08ccb6d138e00fc58380550ef21a2c41f8741008a0c642ed87ad058e090c4cf89a70d8a0b64087838107e6342c40f81190bca008c21e887504c6044c161845b092a160216cc83f0ef2271c58382790fe21f9c0b387e50fbe21ec6428a6705f22842163c779107e1eb402287410d162db44e3803f160e0cbc160842b07020fcc16385e50046000443a8883082a195c22e879f0f6624ba0acc15916de00745b5805516da0d340becb6d0a42025c18882c304861a2c5a7877916be20fc3d6874116da148404b831107e603640be8b6d062214842ca8b5f007e22dc240866d0736255c1ca83010aed05f6121843713ea2f640be42c396da10dc46989f482b306ec0ac82bf11c62d7c00e8b6b16da26943bc831907e62ecc160896e857f2d3c21f415996de2db429089a511c606ec5af801d16d600fc02a8779107e1d04022867d0f5a27b4161877916be20fc3d6874116da14844d288e3037600fc16c8b6d16be00fc20e81f9065e05645af841d007e2c1c42888c70b42200460b831b18450566555831f080210340ac82be85b3090c4438bb3169e2624390836901b2255c29f806510821c940f642c38fa2025c2ca83110486221c25388b7169e26240468b3501b2019417e42bf80ca1daa0c1ca9903050aee007879a856b2a64513427f80521e6a134c459081d08762218820827b116409e412b82322f3a00ec87d003a2dbc0958b6d138e2a5c02a89830a3622b42cb86850d9604641268123055e18d42f882ad174208741ce85a9065e3452095c12b024721f44c18122825709a400e8b6f16da04ac1278b60825709f42cc898310fa2c1c1368cb710ae278c47988ed15e6024429b820f152e04aa13ec44f0e860afc68a426d90fa2c1c54b88cb130621f415f840f16ee2a5c47f426990fa00745b78983024609a42278cb704f22d82134c87d16da31bc4c1812303f60454156862709ae0aba091c123023a2a5c10ec8ad11a107ee2078b77152e24e20d5c803084210f200ec01d03562a5c2ca821d103207ea10ec8ad023228ec54188310d8507ee45689830e3a1d5c63b41ab803a187c68a41898282173a003c81510721f7c00341878232204a0c1c81b0ea2061a05dc9db1019007600e80bb08920fd44e88b848177007405d83f5106216541d3859303e21c9c54b818f02222a0c08c831510321edc49683bc81771de433d401d96be015408880bb074e165463589d1152e270447781ab090a112438684af04c620643db81f308920e9c0d584850b2a14ec2568177017e1b64249848d18d61a7c0d2813d0692051c03c801c817702ec4e885750f0e16541d385930dde287c54b81f111de044458b81830176274443e8595074e164c54b88ef0222270422c813d130609c20c1c433151604640ad86fb1192260c297401d8f3e00720adc19b03120e0c15a852d1571055603784ac827b06940aa40bb952e0fd44188111074e063c54585291182015404b82c3152e260c440807b022a0aec1564043817601dc378881d0b2a0e9c0c18111132a192c3bc88070e1a010c09e827d04da056c4b28cb6830702ec1d3807700aa2dac02187810f0e125c04b415b932a19a43858b0b0d02056c36f88771926063416f413d87ea1ed40c788c110622c2c6678a190595010e05d83a700ee165433486f1103a0154354870d01fe07ec13e822b04da09fc4c3864b15ae16b43d381831616112c43f813d0fce271c021811283f701dc05d83a70e1a015424b8096839f08745b640bb8de202ec5b041118aa62db207fc7c9033d01de5b7807716c209e45b6877901fe265432586f1039e044465b8b71115a1d0c346877903f61d245ea81190942066403884c483ff093434e4111915a1d8a071c9cd01c501de5b786f1103a07fc03b81110de22124403407781fe2dbc378881d093e09a437880770222172c403426996e21c043c3876883ff2dc437e86750f0e))) (q (q (ReplayFast.packedGroup 6 0x2a444628aff16fa2c4c3ec873918ee183c35684a3193907fe054828516da2d8413c805716e20b045b5868b115a260c4e3831911121a143f387590bf607fa142c23716c1069e41f8cf90e9233dc34582751766172c16081f916d6260c345883f0ef220741d987490cd21aac3ac85e5049a12844368329034d09d641f83b30e92111211bcb5f07661d6441f8749103a1de43458ce9049a261c5a785e509421b944bd886d02ce1ad43f840b18e1e02c4785421f9dfe1d7c7858eeb0e3102c6351860a815335fc54e8e0f09d2134c2e182ff1a26087c74d85d916da2dac31280a91ef2378c4958eff1b26174c67689ab1d46177c35380b11afe364c2e98e0f0c4624ac67d85dd1902373467540b18c0e02c4785875f0e1e0b82058ceff16da087c5b586251c1e24ac6bf8b61042e33e427487791b26174c67689ab153a170c17f8d131d363a8c2ef86071e161c3c5af883f0f5a0fcc01f80a90632271c0848d0d1bc63eb4345824d160e0b642ed8275004621b443a884b02262684511814b0162046c5cb421f96c22db402b8b710ef20fcc10f87bb046d04263ac88288153383c6bf8a9d16c2085c27485c305fe344c2698b5f107e1de43118de312562db402b8fd91f5a3bfc1f984430f5a364c00c85d319da26ac2ff80a916c21de41f98381103e1eec5b68057046e2dc2054cb6b1d3614247518eeb107a373434585df0d4e1a945218ceb0bca1d4c7858c8100023c845fc8ef31e0e3c7417b85b301523ca45ae811b0e060422054cb5f16d600fc28482ad065e10740544237915a1d643ab883f0ef21a2c12681990942185c3db8641134e01c457f8b7d118a098c5868b1308de1f641ec8a2115e107fe0ff820a843b0c442ca88cf0905069e3e286ac833720fc3bc821d0701037614d80dc830b271c5838375027d05be7ce8f9f16b61fdc53187e30cce19cc31e86ed0d3105b62f484d90259019e17e806703d905ae01f850905de30b20adc573034505161888521070e27846324111870a100c4f041018cfe0c02057cb6f089a0f1a02bc057008a2d8202bc70d00ae2db405789d116de1e1c57d88ef121a19a44c3891f03162cec2158311103a076c66a83d7137e11bc4ad85a30782053c43a8b6b04161b3c1608092815f015c57d8669130e23bc0b6818480af1c34080805716be05145b68b6116de2744188832308561e1c57c8ba907ae11bc41f811113a22be43c388ef19aa0b04327896316d625ac4328a9711d605ba02bcb6d020205145b0811116be27443c381f915f608dc0e7829b03420064007842b16de0c4429086ef175226cc66d83d717ca12dc0bf817304b2138441b89370ce2015c05788f507220e242f288b703be07bc24c874f052a0dec02082cd09a905165b6810108562dbc188878715f62d840e781f303b62ea41eb846f0f0e2bec0e781f30dde2c5c587883f0222056c1f984c1169e008c2f28815103e193c0b5899f14ce066c1fb410196da069c5b089d10f0e2dbc57c8ba9107e2d7c14d81a1001e0c4429088ef1886202c61e86ef16d60d3401f817d00a2012c1808101169e2ecc36e817f0f96129c5c5808d086e2bf2080c30116be2dac01f829b0342090c48a8a5b0202013468483851a0603a41a9814484b32dbc2248600834f2d7c3c38b6107e61304152881504b22db43ab8759078a069c5b783110a421e1c57d8c4302562f5c4868b6b0bc2142401f81df03a509663ab8759078a1e1c57c89bb162e2c3c4e8880b169e31dc2f2897d064221d4316819b941e066c545423796de0eac142890d02ee2f920f9c9e90a0d076e1d383ab178d073e47b880a830f0f0c38441058da21b4c082415b8f0e0abc1f94159853600fc0ed411196c2044440e87870de2061c52a875702b22dac57d86691352202c46e4159822201dc5b08055012e20743c386f1030e01dc02a84c7046e2dac5b6852106220b0c12c88b312dd0446088870c82a721141f383e482232d84088881b0ea2279a088cb6f02a601544e8811103e62a5c04b8b6a822305643ac875713a226a43c38af90dde2dbc0a98b6100aa2c5c4058111012e2daa088cb6f059604444a2815b0f6d025e5b68521012d011e5af8b6b083a00fc009804682b31e1c5b08b5f00aa054c15783a516de2bec477890d17ae13941f98159126e2db40e7840919b50abe3ac81a716de1e1c57d88ef121a2f5c2728b5f107e1a2c3d685e51806006400083a7055a2dac582847316da10dc131852112422bf430042ad96be107401f8509133602fc1c7415391de054c62042758bca008c43a8a1b0225054e4778b6100aa1e1c08c883f02a601545b0827482a734643c38b5f16da20fc3d68b6f06221484621868b16d600fc16182430e26054c45b8c0300ca12042ae8c0d05f909d65b78b6d0622148409542378e920f120f0cdcd0b9d05664908b6c82571d5c4058cbb169e2dac161896e82471e1c47a88f7135217945c64119800e2dc43c38ca4822b2dc43c3834480b32dc458d8522803b07845b5400796da001c08a801d00aa14740d28236800f001c54b801d022a2db402c89c716be22b409586850d9604640fc87bf000220642f24119915a31e2003cb6116d6001a08ac15900b209e408c8b6b152e0c645b689c7115a09d45b58b07024624e411d81150e8631e213ac11916d6056402c89c7115a01c454b812b107e) (ReplayFast.packedGroup 6 0x16640488b6116da008c2ed80a4804700bc02b8b7100262db40248b610e82060408785c10442003c158829f107e1de43d688490d1616644e3811f0bb6090c01589a7133e01c41318023010e1634450816d087a2ac45338561118a02a2048cb6f01be19141a68521062205ec230813b0956030c5b5803f03d202344eb809103da02cc57940eb95622312054cb1312b21cf2038cba507ae30cc11f83e503f9014e1f28560805f2d84024801300ae2dc40c0884900a62daa009cb610e821a2c3bc804916da015c5b8821707020fcc08487bb16be0a9440f8757169e17941268001014a004c1d383af19762dac038824d074e32ec5b5803f0486269c268897d09422c1c43a877d087a098c089802f00a20402038cb6f069a0e140a2401396da2d84345877907e62d3c052875707020a9410b8b5f02121d0402b8b71009216640548b61042e1a2c3bc83f30bca1d5c084824d169e0e0440f82a516be1eec41f805716e201242cc8b6d094201c45b5803f01d62d8410b8b5f00e22dac01f868b021212843bc883f00ae2dc4024859916da10ac00982c681d725c44b7897d086e269c58382c710ea1df421e8263022619fc08840a996de1484188817b0bd212ac0978188814b10dc215824280e32d84345810909421de41f985e50eae09345a78381103e1eec02b8b71009216645b681990f6e21c4320861700e2269c4808aff16fa2564634404996c220fc3bc81e10f5a02943d781491ef2015c5b880a916de16545b683110a420d347c686231bc635fc54e8fd91f5a3bfc34580eb09d2170c17f80491e523abc095800f1dd605bc3128261007e05f43a38051009611b418089d71a22030c74d808d14861d4c5bc88a5163e2e7c7908f0b12be31d46c981a682df047c3458595107e1de45b588ad13062a5c43e8d150486134434d88ed134e296c12f85e508de1f6c0bf84de82572d840248f291afe2a7402b8b7116da02a45b7814909d2170c08f868b014a3de41888521069a3e343bc86231bc624ac7ec8fad1c1e0fcc3dd810902e2134c3ab8d93049a090c63c85d3025610dc4d38b6b1d3633b402882c506021acc0b7408d96de05cc04684aa8187015c5b88b6f0b2a2db41888521115a2a5c43e8d15048623b437984370bca2f3c26f883102e62a9c3004049814a052402b8b7116da2d840548b6f03c203ac0038b07023e1a2c41f87790f5a1654188842b074e0f5c2378049001e0b045b588ad13062a5c43e8a2919e21a6c0ce864f0ca2269c4b4825f01861f5c3ed81b102fe1192024c0a916de2db402b8b71074e16542158b61107e1de40f087ad0f5e0c4429083f302121d5c0c4820504020124553847103be129a075cb070d16165441f87790d2e1d245ea8275130e053c5d987590bca0e9c4df82c11112152443a80eb0c3107865b08181907e1de45af8bd50eb21d2440e8b07130e19a40a7824d0c62024c0c5820a814b07845b0883f0ef202a45b7805716e22db41a681810f5a1ebc2ca83110a421a2c13a81ff001e17042dc827b0432015c5b881ff0b7217045b6800f16c2078413a8149160e047c345883f0ef202a45b781810f5a1ebc2ca83110a4222b44c18a9710fa345412184d119e223b437989a7133e270c4eb85e507ca021c5e781d91062035c3008a5d014908665b5803f02fa0144025830113ae086445b8bb3169e19942dd891303da05fc11b84aa843300fc0078b6f06221484121843714b6270c1f28219045e16ec3b542378986327a117c385069e30da0ffcb610d16078441f877901522dbc02b8b7116da0d340c087ad0f5e1654188852107e604240b88757048606241268437040a0804095805103be0c0455384aa83c32d8441f877901522dbc02b8b7116da06043d687af0b2a10ac1d389bf0b6e172c2df89fb0d660f94084875703131a2c583817103d6152443a8187007e010468e89388303015c0c48b7082932db402b8b7101522dbc2ca844912421b64290825906222d8441f87790f5e06045b0805716e207844568b61107e1de43d78b6d00ae2dc40548b6f0b2a112449086d90a420964188898309a206243d68019124e2a9c66d814883c307840c4418183021eb40f08019124e22b44c184d1154e336c5ab418180ae2dbc5b68b710b2a1124490852104b20c441a688cd07ea0e840c041e196d62d8441f87790f5e2db402b8b7101522dbc29082590f5a122422d418996be23342e586968153015c5b881ff01522db411b8b6b05823ca413086251d362d840c486231bc635fc54e892b1fb23eb477f82751d5e33e43a38d9304ae174c2e18ced05fe37b40d38c7508d63bac4af8f0b0ebe34340f08b95045e373467541e19ef22de44958d7f1dfe0ed4779870f02363c1c5cf8b1f0f422d7478e8f131e2a0fb44aa836f03c108de5b081ff031202a413c8b6d00ae2dc454b88ad196e014c43e89830582049a0ffc23716c1069e4958d7f0c7618cc6f6418983fe3ca405481a1050a0a6c00c8b610c46378c6bf8a9d12562db402b8fd916e23eb477f81a709d23abc2e182ff052a2dac74d86250a1209840ac8eeb0e8e26d46e68a4308da08246eb87531bda364c31d85d318ea33ac4af822f1e162e547908ef3173e3c1c2d98f1d16ba2e4c17a87070e06343408d869303110a56345883f0ef222b44c18d15048623b44d3899f0bca0da404383bb103e)) (q (ReplayFast.packedGroup 6 0x2db40128031053600a40078b7108ce11a429c844f16d62d8441f877903722fac5b780431062043c04c8279042a0ebc1158079000a012440a87ff016a22bc26781eb10e62dac54b821318da049c559880280932dac41f8779115a204c3ac80b2800b1f9c11d8c1103a2307c0eb800507bd00c6014800f16e2113c5b08b5f16de20745b58a7b00c100a602c800f0052103c5b64029812200a43228b6c805300a402c800f16ee2dac51c800f16d62db454b8b61107e00a43c3809116de00c41a1842b13a20c8c0248534813b23bc1e04029801e0164014840f16d900a65b8809116de0164012809d0052088413f4029804a02445b7809d00522dc40078b6d069a027c1d783ad0131027e5b0883f01222dbc5b8800f16da0d34012805916ee2dac54b8031031e08ac32380a5009102765b08b6b01222d7c40b8a7b16e2003c5b58a97160e00c45b68327059202ea048c00f00b202442078b6c812302445b0878701fa027c012822116da027c5b5802500b200c415d8a9714f6027204fcb6b00622be44548903120a09e418c85e5035a1aea048c059001e02442078b6c81232dc402c8031004a003c5b58091044209b45b6408396d623cc041409196d6260c007805916c209e45bb803101d501860488ce880b3003c01285c9187900c600780a7004a00c45b5810d16d900c60538031001e2db443388b7068628e2018c00f00b22dbc28c80a7004a06e45b8859500c2003c012809f014e00c45b6406196d606f42458337050617ac0308300806321f45b88c6f005e260c0184059814e003c01280af004a003c1f58059014e027c0558c6e815f2dac0868b6c8157260c017887d16da00c627b8a9710ce00c46788341035e17ac2498b4c814f009400785c918ce06d204fcb5f004a003c3bc8b07013e261c2e48c6716e20dcc4f78178813f0ba424f8b6b021a2db2030cb6f015e12242f14031837214741a38676805f22b45b5810d16d90096012800f005e029c018817b0a3227443c388ef0a6a117c1438b6c8063029c012800f006201845b68b6b0f0e09a407d4061801e027c012878716c21eec0304031804a1e1c007803101f501de03b8118814f00945b783ea80c327243c380fd11de018443e80310cb602ac27e84f716ee188430b81aa80c31e1c07e80310cb6029c39b8b6c805f00bc012878713a20dca017c061001e02c4017826916d901860128b6b1886009457d8b6b00c2003c01785190f0e2d840e7810903e621f454b80c316d62a5c43e802515f61e1c0178b61039e07cc5d481db02121a5c41f8061001e146404f88ef0cb6037c3a18b6c81bf0f246368bd3026233140f5826300021294257817f02ee048405f810515c9030e3ca87bd02461c9c5e9817f1422111c66b40b1801e00943c3803116c220fc36a878715f623bc4994061804a1c32017c0250e1a2dba012cc6f16e2003c0d2802f004a027c5b0806101c62b9c36f877907e61a2c58380f514e61c8c2f24061801e146409e806116d90096058800f16e200bc22c8b7716d6030c06f8b6d004a191206fc00f16e21a7c06f8b6c8187030c5b640f594fa0fca061c00f005e02c40618b61107e2dc45b58a9708b22ddc3bc8595130607ec583887d11021a2c07a89e5064e05fc427812111fe276c55d80bb140a0a440a687a3022e1a0a07ac279138e02a2061c00f16e22dac3a1898301862d82059cb6b103221f45838983152e1524379827081632dc400785c716c22dac4c180c280932dac43e8b070622260c22c859505020f841eb805513c611bc32786511402179c10e80a8805f027c01780b316de2d8400781a5009100ae42283e70055012658387790d160c6408480e307e607ac5738a7310ea0ce2021c043023100be5b68b6b115a2dc405880f504de003c2cc8b6b130602cc5b7809f014a134401280eb044620c45b5898310fa069421c8a9709b6196402086df0eb61e9410082a3005500965b5898316e21344052800f0b3221f458381a5013e2a5c2b58c190f721c9c2fa80eb09f2088c012820f03f231e2012c227044a1664024862f004a08d411c802e81eb2dac4568b6116de09e45b58983016603ae4048b6a8163003c5b580b316de027c3bc80b081c71de441f87ac81bf1ee413e40b396e22d8405980df16da0186345800f034a027c27b803f05a220fc3bc86e70a3a0aac19885bd0b6a030c0cd83f307361eb44c189890c0630ac3888207165629fc2f28a7d08b621fc33586bf0d8e0e5c51f8487091e098c42a83b900c212a206fc00f16e21d0c5b640b396c22dac059898301871a2c3bc83f30212218a059c00f16e21d0c5b640b190fa260c26e88ad152e222465b8cf10cce1f8c12d40a9960e27c43f38660813f2d7c5b0869681232d7c334898d01220a4409a87e681232d7c1e0866901c61a3a007c00f008a2d82038c3330479019e4cf897f12e5015e77f80b080a7123423b86cc8093166411382350c5d00be00b81fd00570814029402396d61424248883d007e019c17e892701ea2092009c4b700b5003e5b0804916da015c5b887790d161d0441f8013001e08840c0810f10921eb4011855b075a0ebc47986451a2a2dac01f81e90666086c3d4809f17661b7c4d3899f160e047c2688989118e1b24075818480472d84024801300ae2dc45b68181109209d441f87790f5a0ac400787410d16) (ReplayFast.packedGroup 6 0x843bf88ef0006001c5b48371176601340dc89b903de07dc6248b6b1672090a026cb610d162db45b785950bc205fc010877f06e22ecc57d806516da00841a68003000e2da402680c5018202f4621823d16d501360038b6905360a3a01dc00d16de14843008311069a16542c584b3026e08f405e82a7002a00ec08181070532013421483d680cb227c43a88ba8043001c5b48021075e0eb45b6834d03d22dac456898309a100860038b610d16000c5b7859516d20084418856b0b9620c45b78595153227544e98bb30be614941218b6d086e26941888c0d0c0230cc553804b05860e241cf801c80432d84345800316de16540038b690e5e2c1c54c80210b9203dc032811f16dd019632c813d0b06227c5b585f31176045443f86d7116e086c3bd8b6d07361a4439a817f00ca07a2010c00716d20084043853905360a3a07bc31116d9019603284aa80e30ae41df4065854e1322023c8e304a1011627784f3084e106201ac22b045201c2001cb6100061d5401a868b0a9100d6001874d0eaa2a643978b6f0b2a2d843458b07049a17cc5d9813d10ea1df422486088007001c5b4822917921e045b7859516c2000c3458b071292011441889d313a227542a48159041e276c1808034808b001c5b4822b04522dbc022846102be2dac0f48b6c808b1e04583894916c21a2c0018a990e5e2dbc2ca8b6d0a420c443008c3f0976276c09e8158806b14ec14140039532001c5b4822b0452000c2b48567008e27446878b6d038a07a2001cb07000e2da45b0868b15321cbc1148bc90f022dbc2ca80031062274c4ea854902b2083c1808283061e14ec08c8045140a059c43f86c915a6245c5d984bd065a2db2001c78116d225240e68a99045608a45e48b6f0b2a18542c18a1116d61b6443d88750536049c25c8485096612d402c83ad060214e40d986ff041e00d40f580f70416000c0f6806508461094154412796de11245e487810b2a14ec2f5820f037a07ac54481270d2105b625f8d0c82d73eb438a415f906211241e84159976618320a6c5cb134a26420a4c49d1a2603fa0a3cfa50b8905165b485cb1a4903fe74d871901fd04f64e98722826b191c43341319ef2243a097cb6f0b0a1b3406484e08257312c5c3412782fe14a4256412396d62c1c4e384bd111232440c140d5964e3a8c10f8eb716f233ec3b9805701a9047e22481198ade12142704115976622ea088cb9f16ce1d9415b877301f903fe5ca80fe821f24ac28541098122097207fcef301fd037e04f80de820b024416a40ff814e3c1c5bc80ab01fd0226495808881ff1dcc5cf8ce481b31d4c4618b7901b103f604f80fb9f4a037e06f82d481eb223406ac09f173e035416a40e39f4a097406fc715012103564538090818f3dfc05740c385b63c7c17340bf9e3a0bb205dcb930ee902e65c98f9681632c7c3ba40af963e3e5a055cf0d1e45029e785875e8017002c398409f9fb21c5a04ccfd908fd02467ec80b8810f03fc5b840798342056203bc77f0cf501663858b70808f2a640a34043804a16ba006c00d066500a638d8b6c804b13a42cd401596de14841834007808600940038987023e00144718669103a1de418c81bf005200545fb808700b2268c4ce87c0802b0c645a18bb2800f00940028115000e01dc424804716da2c1c4568b6b083a2d8430d8015152a2a3c53781a310fe0cfc41d85f7191100560028b610376001c0218025008e2db445683a9116e045403b8849138e22cc45a82b5057e2ecc3c28b410e4e244c50b858300f20052044c2471a09011e0028043022a001c03b8849004a271c02c8b0716da047c04483ff08222d8434480790376186c4e28b6b057e25f401f80468113010c01289c709962db400284f5075201dc08a8007011200540488b4b186a1d646278b608123001c021802501122dac01f841d023e2c1c02c8005022a21244e38ab316c206ec4e282bf12fa011e541833f034620ec43f83210bee10f43b381c70e7a044c3ce83a4802b2dac197803f083a0cd420f850906c62dac197803f083a0d940fc816b002a011c23c87bf05420eda044c9c7000a2a5c3658a830eb20d845b0407996d619fc0b580be80ef00945b085db0ef2001433e8025107e1fc43ef87e50086186c02c8321138901664e38a8f15622a2a012c059000a2d8441f802480c3222c43c4059800a01645b5824f16c10166003800516c2269402c8413023214aa02ccb6101c620fc22180050cfa2db421d89a5000e0cbc01f841d16de1484032864f023210144ab876a80931324255404590f629945024043800e001402185c70229010e0028b6d16c20114021824f16d5010e5b0800504d201dc021404596e22c7406a4043934a14aa003c007000a010c4a78b4e8087001c3ab80050eb223e45b089a512dd001e0218779000e2f542fe40078ef2001408a894f16c226941f9852b04862db402a80071766148413d80c71225010e5b78319000a010c4a78bb2808700145b089a5048500c639386c88053253c15f402583761d2438f400f96be261c0af4005801e00a4002845916e21e1c4188372800b001457d8b6f005220c44778adc800b00140228b60800b2dc4002803116da009400781b90536022401f8d1b0052119c234853917d6147419881e9173a0ebc115807914a60bf40f18b34806306045b04005960e)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc0cf84b10dbe29340ad8a0c80cb001c0018b6916d60a6c01786251c2205b46bf8d0d0482114c26985c305fe344c74d85d91d5e31d423584f10582103c7d68f79125615ac2ca8f8b1b9a014e74d8eaf18ea3ca468682411bae26ac7518b9501aa181c30e875d1dd60192017cb6b0c4a001c708816d000635fc686824116d20a6c22984d30b860bfc6898e9b0bb23abc63a846b138e13c41608f29081e3eb40068b071ef200fc0d0892b04520d2c2f583011b9a3a8c5ca8a2b1dd61a94779887f005e061c0558201173e026c3ae8b6716f202ec7bf809f017203ea019c00716d200045b58b6d05823ca4001840f1f5a003401a8f791c2205b46bf8d0d04820a6c22984d30b860bfc6898e9b0bb206843118de312562dbc7c6834d0b2a0c4429083010626013436682830bc204bc56c8dcd06963bac1968a2b0e3211b4019850d06a615f42bf816902c62d240ef8c0f08520e4a019c12d1486364c4b38ceb19021d1408d8ef3111a1c14019403580022dac0038b6900060a6c0d48b6d006a003414780bd047900ce5cf8c8701bd0006003800316d20a6c0d0800111de2bec62488db028a08a411585590a7a260c5b780330002001c0018b690536114c5b081a111de31240628bb70efe0e9c29e8b6f028a156400c8b6d17ca10ac00a817f06fe1aca019c87d152e274467889c10aea33340738709111207740aa400181ee0004029800700062da414d800103420eb437f8983006609cc0358b4c806703dc003800316d20a6c229800103420eb437f85ef11e62d842f6828b0f0200cc3a78267041207745b682870fea260c5838693131d014e0598b07152e083c0418301069a2db2000c0f7000e000c5b4829b03422d845b68053160e21f454b80fd018a260c6788047015a03ac4e38c1904461c2436f879f0f4a0c140818b6d00a6001c5b480f701fa260c05680eb0446000c583829b034221f454b8cf1138e1c243cf8305003a08041cf8c190dbe1e9449c80c108a62d842cf85910b0e033c58389c705961a2c54b87810bd627dc0008a170e5a045c14440cf93722d340f281e3019e18ac1c441038d9a013406783e5014a0f82056cb61000e2da407b8b6d00a603f40628047000621f454b898311123ca405e80c1160e3de4708816d1afe3434120829b08a6134c2e182ff1a263a642ec81a116de3e341a685950622148418985ad09c204bc56c834b04e6213c751824b0bbe1a9c75780ad02723302056c0d51f5a253422084f9015a0bcc17d857c81fb2a5c43e8b07000e000c5b4829b08a606845b084e70bda2edc3c08983111233c407e8b6f0b2a0c442f084e102fe077409081d913b6035a029c00700062da414d898300a601ae43e8a97092612340354053800e2da40018b6d01ee37340818053017a2d3402c82291f1604d47d68eaf1d32001c708800316d20a6c2298d7f1a1a09046eb89ab1d463adc0b685c305fe344c26985d90bbe1a9c5b080c5008e087c4c18f29034200644958b0710fa2a5c4448cc1138e33c4673870904020824349824b19f6181c775806480a7260c14d8b6f0b2a014c02c4103800e000c5b4829b034217b44c181030a82014a081c00700062db45b481a10bda2d8414d8bb709ce040c114822b026a3eb407b8dcd0d9a01642cf8f8b000e38440018b690536114c6bf8d0d0482375c4d5816d0b860bfc6898e991d46177c3c08b610fea212c3578eaf1d6e33ec303898309a6176435381a1003224ac583887d152e222466089c7003a33c467387090a66099c3ae81e3166a225c7948eeb00c9040e5b78595062201642f084e103ba11f207ec7f501d5014e43e8053152e124c03540df8eba2d9c5bc8f7f0eee3e447d380de81ef2db44c184d1000e2da400680030536068401f80fd017a040c0798b0710fa2a5c4e38c190e561b7c3d2835d14561bfc29c85eb01ed040e5b0800700062da41608047017a00345b7834d0b2a0c4468185210a722b641ae82eb0072029435940fd800e2da40068003007e0a6c0d084e70bda0a2c01a8a2b10fe0d745838a9719ea1e940f281dd0dbe306414340f783ba1a52079c1a90479039e54b887d000600fc0038b690536068439581f103ca078c0ee86df0a2e1e941a88b3281c709046eb89ab1d463adc67d8ef3111a00bc5cf8b6701623dfc04f80b901c501c66438fad01f901ae67887a480cb3adc67d8ef3111a00bc08840458bde2e2a017c6231bc61c1465386551901002629c828a8007000c017853d001100be0018b61000e2da460d872f160e2a645b5813d14be21fc3458b81041e00bc0dc85c916da1474198806b0bd634ac27d846909d900be34589bd138e0452004c007000626f45b08b6916da01940dc85c901ce1a2c5b58983001200bc0798c76805f001c5b6806500062da42e481b901ce2dac4c1844f005e048a004c44f16d217240dc80c5074e0d0c2e6885906b201142c882b90011019600189bd16c21a2c5d989c70e5e2c1c54c88bb10ea284460088ed142a1b1a026c52700e100ee42389a70d6d00863f8829b176d000e5b6834d0042000c5b7800716d200ec230855d0a720a6c147403b804201344e8802116c223bc0038b690b9631245b5868b0256157c2dc85c10b922db45b785950bc205fc3bf8afb06e22ecc1fe8971130e00ec032404d804227445b68b6f0b2a17840bf8b610d16) (ReplayFast.packedGroup 6 0x42e585c9115a2db400c802309e2271c5838f791d5e2dac74d83cd0c4a1d1c0068f291f5a16e42e0816d1afe343412085c3034224ac5b08e1105fe1a2c29e8d131766364c63a821b0e4e02d44b3846b060229bc6768a07135621fc5ca8a2b0c0e14e442c802501da0fa47758dcd0eba2de4071402596d600fc51f836706d6140c5964023800e2da40018015116e22b45b68019160e2dac00688b511662d845b7834d0b2a14842f0839b0c021a2c648817f17661524393891314de281c506887f09920a9c681401996d600340d08023054e03ca00ac00716d200042e585c9002a006403b80150a7a001c5b480010b963ca400c8f7916c2000c0d0829b00ae0ac41ab8243134a3bfc2e085b90b922f245838015138e2db40178053005630ac03282111d5e3a6c1e686250e8e080421b82051dd611b43a98b79130e33e44c28989133e269c060803f09e23eb40b68d7f1a1a09042e1892b1c22020c06e8a8f03461b7c43f876702261be45268025059e016c3028f8b1b9a0522041ceeb1dfe3eb4120892b1516364c4b38ced0c0a344c63a895f11862e7c058809f04ba024438a8fa5190e3e2c4a5805b0622055c2ea407796d6260c54b887d0d0a25c403d806b822e1bca032c0c1056200fc14d81a103a6061c43f893500ca070c180402b84862db44d2843705620684268801700ca080c103820500550196158803f053606840c381fd10fe05d4515853880af000400a8019005e3a6c1e6800309e23de40038b690b963ca42e48fad0b7217040b68d7f1a1a09042e1829b034224ac5b08e111bc60bfc311853d0076344c2ec8065130e261467c80351dfe2db4757862518ea11ac020820104120844349875302822de401282cf13563a8c5ca8057173e02c404f825d01221c547d280af1efe2d9c78386c10dea3202032c02f1d360f340038e1102da000c6bf8d0d0482170c17f8d130bb22da400085cb0b92005429e8019007e13c44e38f791e523eb42dc85c105360684495897111c63bfc6c9896719da26ac75185df0d4e087c5bc8b9500ae2e7c058809f04ba024438a8fa5190e02bc7bf806504222d9c7838eeb1de501065b686251d360f342ec8eaf18ea11ac01f84f1138e3de47d68d7f03a60764032850f0dbe01042c18eeb046629146c980ff18fe1b82032c1d303b2143c36f858312962a2a029ce9b079a000c278800716d217247bc85cb1e523eb42dc85c102da35fc68682410b860a6c0d0892b16c238442a885950b0e16647c582ff1a261764019898719f22db4757862518ea11ac01a8eff0082081c0a1802513563bac07f404196da189474d83cd0bb23abc63a846b007e3eb46bf81d30a06050c7758d930dc203fa01ac9a5048500ce7c58e9b09e23ca47d6824112e2238c6c9896719da26ac75185df0d4e087c5bc8773013e097404887151f4a321c5cf8b9500ad00be001803f002a001c5b480010b9200644e38b070b962f2414d81a1130607c42cb887d12e21b7c3938529030e23c43d2835516da0d441ad84370bae0e2c074879f03be0a9c41381e88033001c5b480010b96000c14d801916d6260c268897111de00bc00c8b6b130600cc0208438806700640038b690002172c2e48b61000616642cf81a1053600543a7820916d6260c4b888ed160e271c54b869300f62224342811718f2324439c872713ee1922017c06b0add00665b6800716d2000c0d0829b000216e42e080790a1233d400680f3017a0a9c273893705fa0f940f281e3060a0bc419584cd181e10a41c44015800e2da400085cb16de165400a855f11de31245b58b6d069a14846068077003202f41c28032803300540038b690002172c4778c4916d62db45b78521050e0c44017401596de16540038b690002172c2dc800316c22db41a68521050e180460683110d1600d45b783110a42303430085950b72170414d81a10032005425a8b6b029a260c268856f154e18ac23e4035806a2c1c0038b690002172c2dc85c100060a6c0d08b61029a260c43e8a9709a225c467886f301e20d5405289c31866278c1f28ae501ae076201acb6b001a0c042b780c9006a30ac02980bd070a25bc05289a512b9014e001803f069a001c5b4829b0342139c0ee857d03b223542bf403596d2003418083110a4216542e5897111c600bc05e8385006702944ae402f96d2172c27381ef0586090a000c00716d206845b08001115a2dac34588b3116a2ecc5b68c91043600341808009038a0c2c515887f160e15243938a0714de244c1fc8c3e8003001c5b481a116c200045b5868b005e23bc29e8b6f0b2a2db4160800d069a0c4429085e102562b6401983010a4216545b5822b070a02944ae4033937207bc161896e801300245b44015869a00345b785950536068400c8015054e08f2017c0071c2205b40018d7f1a1a09045b4829b08a6134c2e182ff1a26000474d85d903422dac01f8b61006a3de45838b6d081e0b0400686251f5a3ca401984f1138e3abc63a846b005e26e40328bdf060237346eb89ab00a6269406a8f8b062214840bb819f058612c436f81e3149a0f0c5064053800e2da4001800116d600d45b68033001a01941808dcd17be23cc14d86251c2205b46bf8d0d0482114c26985c305fe344c74d85d91d5e31d423589c709e2103c7d682c1160e3de401f892b00a629047c583110a42)) (q (ReplayFast.packedGroup 6 0xc5b481a1115a2dac5b686251d5e3a6c1e687471c2205b46bf8d0d0482170c49580010032364c4b38ced0c0a344c63a846b1062003414d802105620d5c05e87a716de005c04d84f11f1600242e48fad0aba0b047bc80231b9a1272011cf2916d62db43128b950c0e1d745bc8773013e097404887151f4a321c5cf888d1dd63bca010c00716d200242e48fad000215742dc85c1002a000c0d08eaf115a2dac74d83cd16da18943a382c11e52003400c8b071ef222dc0b68d7f1a1a09042e1829b12562d8470882ff0d16344c5d98c7504361c9c6c9846b12ce33b44d58b950c0e008427880b514de306443f80950736008c05e82770f4e02047c58a430eba2de43b9809f04ba024438a8fa5190e2e7c4468eeb1de5008e00380030002005400c8b0716d206845b0868b17661c9c45b88ad16d600242e085b90436008405a8a6f183221fc2788eaf1d3638440b68d7f1a1a09042e182ff1a2631d45b686251256364c4b38ced13562e5430383cd0e8e11ac2e48fad0aba0b047948f7910b2009407683e90eba2de46e68eeb01c500865b48b6d001a00fc14d81a116de118429087a7062214e41cd82a7011a199442c84e705fa07b41c682d303de12aa004c015000e000c5b481a11d5e22b45b58e9b079a2db4312874705823ca400688b51166000400c8b071ef220c40b68d7f1a1a09042e1829b12562d8470884530072015c17f84f1007614f47d6868b1922344c5d98c7504361ce439380b51b2611ac0048a6f12ce11845068ced1f16291c52289ab01aa26944718b250cfa17e43ef87d4803322dc5b488ad00322db200ac001000e2da414d81a1002a2dac01082b1044222fc4248357018202f44c1897116fe1e9c5b78a9710fa01ec0358684804300545b580011062001c5b48003053606844c180210cb22c1c54b887d110201ec36f8727059633340308cf10f4a01bc11181d909b61e7c011802f0776045c63c402f96d22dbc2318461061214e427381e503ba12aa011c2230f3e001c5b4829b03422d842e580c511b605145db81e503ba1e043fa8b6f061212aa010c01516d6260c003800300022da414d8a9710fa33c423d84770f4900560008831000e2da4001829b03422d8401f8015056208842cc88bf1092114c1ab85c10b72156c05e8243086e26945b6802b03a60764287849900e62a2c47481e90146005c050883301d10056003800316d20684000883102da35fc68682410b860a6c4958b611c22134c17f8d13004600bc7948b6d001a00542e485c10b7215747d68021006a3bfc01980b7008202f43d38f8b008e26ac6768d9312cd011e75782111dfe13c43128f79164e11ac3a98b790ee6027c12e80910e2a3e946438b9f11863bac2824041800e38440b680031afe343412084d30b860bfc6898b6916c224ac0d08001004600bc5b680150b921574010829b006a20c42e085b91dfe00cc05b8eaf09e23eb42ad854d0c4a3de427381e503c6364c4b38ced13562c9c2358eff1e5200fc14d8243014a0b0c182831106161e7c7c582a700be0174684810b00e61e94775835f01fd00ce01d8f29160e3de401f8d7f03a607640c3850f0dbe21f45458a0d016e28640198987130a33e40204021800200542ad854d000e2da42dc85c116da00340178b6116de0c443d382a700420f944e1824280432db4001803f16de14840038b6905360684188800d00021e9c153834d08c214e4273802f00462c1c41881d303b2143c36f8a0d00422dbc290804b03de0122010c2c3048500560038e1102da000c6bf8d0d0482170c17f8d131d5e016c5938b6d0c4a001c708816d000635fc686824109a6170c17f8d1316d20684011802f001a000401c805300ae02dc2358015017a1e9c7c58eaf1f5a2d8410082090d2605041028a430a7a13c47948f791bc624ac0108eaf16d2068400680571f5a08141008a43007213c47948f79008e3bfc06c8eeb0a09008674d8b9501aa181c4d288e30fd61d744bb8d9319f22de40a587730d8203d200ac0071c2205b40018d7f1a1a090426985c305fe344c5b481a1004600bc5b6800d0c4a000401c805300ae02dc7578fad040a08045218209040e080c5b0803b0a7a13c47948f790c46378c14d892b09ce00542f6828b057207940f18dcd0f0208ac1a585450ac601fc23080a11b2610b459a8b27048a3e2c4b3839d05fa28fc2358ceb023a0f9c1198c81139e1d1401086070fbe03641908eff11c625da02dc0031afe001c6868241125638444d5865319d9015e23384690011014e003800316d206840008b6d001a00e429e802309e218940178f29160e3de4708816d1afe343412085c305fe344c269803f10620a6c5b08d1b03b2061c7d6807310fa002474d84610bb23e2c7578c7508d6014c0018d7f000e34341208e11135637346eb4053806a035201ccb6903422dbc1a68461001100be0038b6905822db2011c00700062da40d0800108ae1154696847516da2da429c84e705720a6c0d0803f0e9e142403c800d03d2002415385b900720f9418281ca802b15542a6828e8003001c5b48003053606845b08015116e22b445988b516d62db40068019004600041588357005e086c5d9868a805f0c0429c802f14de037436f868b19220572017cb0716d628ac43f87fd0d1500ae1028201040e080c0a94001800e2da40018015116e) (ReplayFast.packedGroup 6 0xcf45128eaf02361c1474d805b16e20e9c7bc8eeb003a18947088d9319ee35fc2e980950a8e170c5b1892b00e6344c3118de319be31845b481a1004a02044af833d144a02ac00582e30bfe01b41708b071a1a2d7c3758015065e00846e6804905b6126c57a80d100723e2c2ca808719f901b603b891100f501a65af801d16d200541978b710342261c334865d18ae114c03e80d1081a0ffc152829d00d218c4049854b00da142404b853080db2d7c4c38021015232dc583806c812f1eac2c4836c80db31644d6819080b7008429e4057804214f200dc01d0a12009c00d865e80ab24ac6bf8e111b9a0132015c42b16c62da415881a10b960e9c2cc83d307aa034401581fd047e05d4317405196c624a41f6821107d21454036404d9dfe1f34381862300d5010e114822b0479009e5af8ce714861b940b0802680832d7c0c5899880733de4278804c805f02443e680c7010500a648e87b3067500860108af716be2d8401c88ef16de2db401485570aca010401089d115ee027c01740418fd62f145988bb506220f8445b804316c600e4010855716de0c442b283d708de2d843598b5f0ace157400e85210ed60b0c129822d00aa150c328851f107e19ba017cb5f16da00e401080290aca15740208b6f08c2118c3e3855715ee23bc4df804316de0c4421583d7003a0cbc46c841b082e00e466d8b6116be2d8c2908057012e1dac02a822d02e6150c017851f019a327a014cb6d004200e44778b6116de00745af8b630a4201445b1801d16da00844e88af716be2d8401c809d005101463f58bc5166216541888051116e016a04fc02116c22d7c04ec9870e7e2712020c02116d21e4c5b08b5f0dee0e02010cb63004200740208b6d16de00e422c840e811f29ec08d407181220adc04140578572163c2178230809b1dcc0384029874e0272001c08112be230c5cf85b3198e28947838b67056e1ddc03f800305a900865af898716c200a44e288b3116a2d7c5b089a50cfa261c5b28c9100ae0082014cb6300522db401c834d00a22dbc2ca8b5f00820074197809d137e1184047804d034200543e3896d0bd6236458580cb082e036c6078b65039a0014334849b0ff204fc1e78bed0dbe152c28181d4811f2d7c5b0869716c9015e37280f8808721ec4aa86da8083010401c8b5f16c22d941d885cb00522d8a020c03916c22d7c2e4869716c900d615b877700fe0974001c0910106000c044402996c22d7c757801d16da18946e68cf70a8e1bac68680410b862d943f580571c2200b43a38cf31a263bfc79486231dd600e47c68b6f006a11247bc81cd1afe010c326802900f22de400f8a25198e27e4640403596da01445b78b6116be3abc5b287eb00ae384477f8f2907620c4401c859506ee13842b78de3003a2db43128dcd19ee151c5af8b610dd6343402085c3005a1d1c7758cf31a262d94311889518c200a403c8f8d039a12146bf8f79006a2de46408771003d014601c834d16de1484188801d16be023c18080510585007e783809f0156006c00f8b9f1a22321c05880850106042204fcf0701562e7c643877700fe09740488083011224c4680890e813b2dbc290842b062216543008c0d0a420cbc4df8cdb0619026e041809081330b5c1be8ea504c902562a3810f16c502361248f810ba102267d3816a810b3e9404c40839f4a05aa040cea50bbd01fe7d6809e80f7102c053407988da029a03bc40b0eb901ce676860480df33ec77a406b81c22db201fc5c9007d01962d38b6480432d944718b070b4e0c6c62e8021149d018624d804880bf05ec290813a808f011c5af405d96be261c4718093105d016e5b78ad912b900fe22c803e80af00145b14053930e24744ef8ace8033144c1d1801880970a94024cb5f130e2d94334813f19d2024c172404596c614844ab80450b75011e308885a808302245b1403f866227aa01ccb65194a2dc43bf40339bc6188c45c403196c6364c019402596c624ac6c98b5f16c21bac6868d7f1c2233dc6e6837c804319cc012401d96d622b45b28b5f00421e043348b6b132a2c1c43e8a9707820a4400e88890b6209340c68167006100d667b8b5f16c2343437585a48007000c09840339256079a010cb6500422dc45af809d16d500be5b783110a42129a012c6630dc6226a011c8a30ac100865b6802116be2d945b589950cd22dac477852e804300845b58b5f09c62d92010c02316ca00842e4802f16d100865b28025004600845af402f800a2d8a010cb6b10fa2c1c4ca8669152e22b44448d150b6203bc597861f00421c9c3bd8b6f1422214c364402596c62dac43e8b5f152e16c44568b6500461d0c059402396be2d945b58a97115a007443e85b10d1a2c1c334802f16be2dac5b288ad17c221f454b801d0b621a340118b610d160084545802516d622b45af8b6510fa2a5c2d888c107ea2f9c059402596de2acc012402f848603bc597819300421c9c3bd8a8b033a072446286c8804b21f45838b5f132a19a42d589190e4e065c2808a1080472dac43e8b0716be265433485cb16d22074012849f0ef2053c094831b124a008c3ab8314804b00145b14023903a1a82010cb6b132a274c4ea81eb1156184a00cc4b309fe083200ac1a1065e01440698084801b3bac06140098b92113c08640079f0202e2001c43116e9000661e8015000e))) (q (q (ReplayFast.packedGroup 6 0xc5af8007103a19a4007898711c633a45838125063a053a003c003000a2d8a001c00316be261c416866916c20f8c3b68761008e008445088b30d162e02001ccf71dd62d8c6c9805b00062da45b885cb1e52004400e85091a1a2d7c5b086eb0fd6261c5b68eaf0c4a3bfc6bf85d3012a151c2e1892b00e6002c7088d1305c602dc3708b270a0a01e431185b9034219a401084f1000e00844e3801d16be261c5b885cb16da189475787eb1dfe3ca42dc85c117922d8c0d086691dd60ac42cc801700263e2c00d88c3173e16cc01a8b671e0e289449d8e9b080e22b4437829113e617a45a98022800f378c1468cc7144a3c1c0558055173e16cc01a80bb1f1601fc290825d0122020c00380191d5e2d7c3758e1119ee373403540198e061c1c7898f15004e22741f8813900320aa200dcb630562007428481a100a20a5c01340138b322d8c15881a113021124188817b00be004c08080630115004601084f11ef22da402d8b710006172c79485b90b82364c67b8d7f0ba602542a385c316c624ac039800b1c22344c1718b5f1dd600745b08d0d0dd61fac3708eff16da3abc05b8625164e141403c8b790076006c74d893b144a3c1c00880ab1bc62e7c14680b1023601fc381802f04b9006e5af8b070042271c4c38669115a1a3416580670a0100465b18f07003e02ac7c58b9f0a42013c058821100fe2d9c12e80c70135000e00189c70041000e5b0801b1e52016c5b88d9319ee35fc2e980950a8e170c5b1892b00e6002c7088d1305c62da40d08b5f130e19a47758021003a1bac3f58eff004a23cc01580391bc6188c66f8c610bfe00f465c8003045208ac6e68031190202045b686250086257c00888c3006e34345cf826b013216cc5518a251e0e2d9c27884930176016403f8f8b00e20b52001cdcd003a2db43128eeb00362d7c3f58eff1b2635fc2e980950a8e170c5b1892b00e6002c7088d1305c62da402d802511e600ac01c86231bc6337c63085ff0cd2261c0d0803d19723ca40188c81000500f600e85091e2a009c484803d040a0542001cb7118d616547c5801d0a1201043cc80271d5e000a020c47b092615b201ccb710cba3232015c01d16da1894311802109e23de402d8b7100362d7c3f58eff0dd63ca46c98cf71afe174c04a85470b862d8c49580730016384468982e31dd63734014859d1bc6318401885ff190202044af807916f2343404c8a251e0e02ac5cf80b100fe0b540488083018e3abc0264029804200ec5838b5f130e19a422980e5054a18c41928093027e1ba405489fd0052299a012c623004a00745af898700362db43128d931afe174c04a85470b862d8c49580730016384468982e3016e3abc3f58eff1e52016c5b886691dd62c1c1e0851103163a6c63a895f00f200ac6f18cdf18c224ec5128f0701562e7c2d98eeb1c22364c67b8d7f0ba602542a385c316c624ac0398d1318ea257c311805b16e22d7c583802b1bc6337c630893b144a3bfc78380ab173e0084278801d0a121bac5b481a1130e19a46e68049054a04b4686802700aa18e405d808d000e01fc04481048057012c2294025803a2d7c4c3801b16da18944ba89a7133e364c6bf85d3012a151c2e18b63125601cc0058e111a260b8c05b8eaf0fd63bfc794805b16e23bac0108f7909e20f0474d8c7512be01e45bc802b160e2d7c3348453054a0094020402b9bc6188c66f8c611276289478380ab173e02c403f82d5051a024408d80830e061f34063402582ca1af200dcb61003a2d8c5b48b6d002a189402d8b711b2633dc6bf85d3012a151c2e1892b00e6002c7088d1305c606845af8eeb0dd601a447988e31dfe10ac01586870086378c6e686231a1a009416b8099010217fc3998a2500da3c1c0558b7118d616547c58d0d0c4637345af86eb1256261c334801d19ee3abc035870315ea16cc01a80bf1e2624a400d83cb045a1142015cb6d00d2238c2158eff12d2016c5b888f316be00745b18b69002a0cbc3128d931afe174c04a85470b8624ac039800b1c22344c17181a11dd600847bc86230056378c0298781045208ac1a580650bfe37340188c810102257c03c8eaf198e289478380ab05c200e45b185210b2a06dc022895c80733e2c01c8bb915ea13ac047870280a72c1c7bc8b6d00d2238c2158eff12d2016c4798b5f0dd6007419786251b2633dc6bf85d3012a151c2e18b63125601cc0058e111a260b8c5b481a1130e19a477580211a1a009437080810bfe257c03c8eaf198e289478380ab05c2014c5b88f8b0e761654188895d008a0f5a029c03917722bd47898f150e06241c08d87b310de014a022c46f008900ae5b18b6908a60a740154069803a2d8c5b48b6d002a016c5b8807700863bac00e8b6d0c4a38446c98d7f0ba602542a385c316c624ac0398d1300b601a43118de319be31845b48b7100ee37340188c810102257c00a85eb00160b8c2ff8b5f130e19a40108f790782246c74d81f5067a3e2c512806d02361c1405582e117e200e203bcb6300b62db403b8b5f130e19a458383c107de26b4501813f16d206843fc801d002a0cbc5b88b5f054a126c14980d1081a0ffc15c8b7f06d615b41cc83970af101de5b180251c22016c5b680690c46364c04a892b1afe174c6f18cdf18c22d7c00e8625130e19a47758b07078214444d6818b1d36) (ReplayFast.packedGroup 3 0x103c00a846708d217ac3e38060800f00145b888e715f601d4010400596ca00145b88056800b000c00e8b6516c600145b4800700122db2003c00716ca1cbc0108b5f105a261c3348b070ae22d6404981330329001e77f8b6516c600147088cf70a8e373412a8d7f09d200b46798d1312562d7c63e859d0c9a17fc775801d16da18945b086eb1a1a2da400185c9066200244fc8d93038202044af8079004214f44c384f1007e3e2c20788311ef2147431180291bc63abc1cd806b013201bc78380ab05c21dcc6f18b5f0dd619a477f8cf700661c0c57a8c87010a0b5404881471f42243c05f800d19ce21bc74d400396ca)) (q (ReplayFast.packedGroup 1 0x2da2002cb5f103a00143348b0700ba053a000c00116c5000e5b2800716be0014471898716ca000c5b181b9003a17245b68b07128619a42888b610fd6) (ReplayFast.packedGroup 0 0x2d9400080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008204000008040000400000000000000009000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008204000008040000400000000000000009000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008204000008040000400000000000000009000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 84, 87, 154, 174, 183, 206, 213, 219, 229, 235, 250] 0x400082008204000008040000400000000000000009000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
