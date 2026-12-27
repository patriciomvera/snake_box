import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a453889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba36c668cb)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc39857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc48831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcd593242)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11d80a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x2022043f861) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d44a835) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc69873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdbdb035e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb5563234)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd4da2246)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11f88e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2dc578a7)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe0dba24c)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be3446784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb155b2b4)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b839) (leaf 0x105603262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd159b244)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de33c5788f)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12689c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x5)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39471865)) (.fork (leaf 0x11718f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0x133836))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1541a815)) (.fork (leaf 0x1e22c4578ad) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120890)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe3dc037e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0x129822))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde19c17827)) (.fork (leaf 0x1622b454831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcf597242)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c66851)) (.fork (leaf 0xee1d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ea39452865)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc05792f0)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x20220438861) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc4087f)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14e29451883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdcdb2362)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e478881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x11018f) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1161ef)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd65a5348)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10f195) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc758730c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2b45588b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb355f2bc)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3983b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd2d9e33a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c4e89b)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xdfdb824c)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda13425845) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12581a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x114197) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be35c678c7)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b23544a855)) (.fork (leaf 0xee1cc33857) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xce595242)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c437831) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc5388f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239462865)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbf57723a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043e861) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e440879)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e638c69873)) (.fork (leaf 0x1101a1) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdc5b1360)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x10f1ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce39471863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb6565234)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1131ef)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd5da4246)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xc6d8623e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12789e)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023846f8d1)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb255d2b8)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae34c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd1d9c336)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc357f23c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x18624c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ba3544e895)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdf5b724c)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea394718a5)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba56d236)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd95ab248)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d197) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xca58d240)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394668c5)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x128820)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b435865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1101df)) (.fork (leaf 0x19a2b44680d) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728e3)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x122894)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac5388f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc157b2f4)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x12622c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ba3344e88d)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629451883) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdd5b3364)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c470881)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x11318f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb8569236)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43685d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59833) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x124898)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43284d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4561234)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d4598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x123896)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10e1d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc4d82302)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5702e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043f87d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d452895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdb5af24a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1111d3)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x121812)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2744688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe65c5388)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10c145) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcdd94242)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c437851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6d05a)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d88a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63746d89b)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2e45a835) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63cc59873)) (.fork (leaf 0x10e1a1) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdc5b124a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd55a3246)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xda1341680d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc658523e)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de39c578a7)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe0dba372)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1181df)) (.fork (leaf 0x10f18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb1d5c2b6)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762744d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd1d9c244)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233464851)) (.fork (leaf 0x1e61dc39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17a2d44e895)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdedb624c)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x85)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718c5)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb9d6c236)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd8daa248)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c728c9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc9d8c240)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xe45c124e)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10d1df)) (.fork (leaf 0x19a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ca31452865)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x20220430841) (leaf 0x110619268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2b44e88d)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15629451883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdd5b324a)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e470881)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639471863)) (.fork (leaf 0x11218f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb7d68236)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43a85d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x124818)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc7d8830e)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11a804)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3583b) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x123816)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f636c5d89b)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdfdb836e)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12589a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1942a835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe65c5250)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b435865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xced96242)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c428831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3b472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2022043c861) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f44087d)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e634c59873)) (.fork (leaf 0x1171a1) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdcdb224a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d18f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc758723e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1622bc568ab)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd259d338)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x15e29c4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b736c)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x87)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea39471865)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbbd702de)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1b23542c855)) (.fork (leaf 0x1722d459835) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0x130830))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x111197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcad8e240)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14685c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1288a0)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1141df)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb0d5a2b2)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43b875) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1762744d893) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd0d9a244)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11e80c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f636c6589b)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3345688d)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c629451883) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12681c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x20238460881)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x11518f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb8d6a236)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b899)) (.fork (leaf 0x1021f43683d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd7da8248)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc56891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x120810)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe3dc024e)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1942682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb4d62234)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd45a1246)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1181d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a2744c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11f80e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe05b9370)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde19c2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043f879) (leaf 0x10de14426))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdbdb024a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x121892)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x112a23)) (.fork (leaf 0x15229c52889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c84dc3ab01f1426652188711206234284bca3d0cce2b4433250958be21992849ca41085e0a4417950918f2225cc4a9508f8f2225cc3e3508da08215744358550a11734e469d90898f5e0a4c52050879a36411468e50858dd61bb437786f1207a215442b8a4ea10705dc51e5081946a17f40a3506184aa096451e85fb0dbd416e02e8a40a0bb01e4037506b947618f4565863aa0cf2e2c0428b8ca0c730248218c0aa0bf309c2fe8c28a0db305c5428c18a0e730d48258c36a0ff2fdc5fa8bcf15022f4283ed07d17ca2fca83ed07d20fe41a45db9077175241cc5cc906f171241b482f906320ce41ac82e905b1d823afc58c505ba0b62c9a82ed05d166941ae8358b3ea0cf419c5a65063a0c62d7282fd05f16d941b68368b7aa0ff41a483b907520de41c45e58bcd17722eec5da8ba5174e2e6c5ca8b8316ea41fc832906116aa2d5c5a88b451f062d0a83fcb6501e62d7a83ed06920ee41d45f08be3179e2f4483d8bc7176a2e9c5c98b8b14de2e3283dcbd1179e2ee453e8bbaa0f341e45a0903f168541e68308b44a0d32eac8248baca0ef41d48398b96a0eb41d483b906920ca41845b38b6916c22d545ab8b51168a3e045a15077a0e22dda83ad06f170941ce839907120da2de2839d06f170d41c65b7904716e141be5be904116fd41b682f906916d5417e831905f16b5418e83390631695419e8359067167941ae835906d1d7e3af458b506da0b62c92835d05d166541a682f906516b1417e831905f1691418e83390631675419e83390691d7a3aec58a5069a0b62c8a833d05d1661419682f9061168d417e831905f1671418e83190651d763ae45895065a0b62c82831d05d165d418682f8b3720c2418c75b8eb5161d418e82d8b1ca0c34174595505fa0be418475c8eb71621418682d8b1ea0bf2cb482eca351651416e5188b1aa0b30024564800aa0af0024563800aa0ab0024562800aa0a70024561800aa0a3002455c800aa09f002454f800aa09b001452f8006a097001452e8006a093001452d8006a08f001452c8006a08b000452b8002a087000452a8002a08300045298002a07f00045288002a07b28dc5198a4aa07728d45188a48a07328cc51b8a46a06f28c451a8a44a06b002c5178008a067002c5168008a063002c5158008a05f002c5148008a05b002c5138008a057002c5128008a05328840055027943e002a812ca1d0015408e50c800aa043285c005501f9402002a80ec9b10015406e4d7800aa03326b400550179356002a80ac91b0015404e48c800aa023245c005500f922a002a806c7c5000d402e3e18006a0131f0400350078f7e001a802c7bd000d400e3dd8006a0031ee40034fff8f6e001a7fec7b5000d3fee3bf80029ff31df40014ff78ef6000a7fac77900053fce3bb80029fe31dd40014fef8ee6000a7f6c77100053fae3b780029fd31dac0054fe78ed2002a7f2c76700153f8e3b2800a9fc31d8c0054fdf8c22001a7eec60f000d3f6e30680069fb3182c0034fd78c12001a7eac607000d3f4e30280069fa3180c0034fcf8c02001a7e6c5ff000d3f2e2e980029f9317440014fc78b9e000a7e2c5cd00053f0e2e580029f8317240014fbf8b1a001a7dec58b000d3eee2c480069f73161c0034fb78b0a001a7dac583000d3ece2c080069f6315fc0034faf8afa001a7d6c57b000d3eae2a780029f5315340014fa78a96000a7d2c54900053e8e2a280069f43150c0034f9f8a82001a7cec53f000d3e6e29e80069f3314ec0034f978a72001a7cac537000d3e4e29a80069f2314cc0034f8f89e6000a7c6c4f100053e2e27780029f1313b40014f8789d6000a7c2c4e900053e0e27380029f0313940014f7f800e138c0024f7d800e13840024f7b800e137c0024f79800e13740024f77800e136c0024f75800e13640024f738006135c0004f71800613540004f6f8006134c0004f6d800613440004f6b8006133c0004f69800613340004f678012132c0054f65801213240054f638012131c0054f61801213140054f5f8012130c0054f5d801213040054f5b801212fc0054f59801212f40054f57897200227aac4b700113d4e25a80089ea312c40044f4f895e00227a6c4ad00113d2e25580089e9312a40044f47892600227a2c49100113d0e24780089e83111c0044f3f888a002279ec44300113cee1da80089e730ecc0044f378546001279ac2a100093cce14f80049e630a740024f2f85360012796c29900093cae14b80049e530a540024f2784de0002792c26d00013c8e13580009e43099c0044f1f84ca002278ec26300113c6e13080089e3305540024f1782a6001278ac15100093c4e0a780049e2305340024f0f82960012786c12300013c2e09080009e13047c0004f07823a0002782c11b00013c0e05680049e0302ac0024eff8152001277ec0a700093bee05280049df3028c0024ef78142001277ac09f00093bce04e80049de3026c0024eef80da0012776c06b00093bae03480049dd3019c0024ee780ca0012772c06300093b8e01580009dc300a40004edf804e000276ec02500013b6e0028023000d3b660028021000d3b5e002801f000d3b56002801d000d3b4e002801b000d3b460028019000d3b3e000801700053b36000801500053b2e000801300053b26000801100053b1e000800f00053b16000800d0005) (ReplayFast.packedGroup 6 0x3b748f65203878610bc1fc5201933e407a8abc7ad1336455a8ffc3c308620fe28f6d1ed14793fde51f8fef1fee1fda8feca430b2221e446c51fb8f5640e28fcc5f50db945ee4f2917aa3ef154c8a451f594723eec7db85a2a39b290c47591cca3e728f48b58a89223d47c64f8911323df259457d8968a35b46b451d51ed84aa040a8f5ca3b230a46b437251e98c36479e2ee85d4a2cf28ec32486510c71407e1fc8abb07f946c621791b0a2a739b48298e6ea3932a5410d51a184a2040a8adc7ab12c13f161de8460a2bf1f2c46c51d19bb20dfc6ed51dd9dc229d47758edd23ba44f489f908923a2290417b80991dce3b7c81f915f14ea3b7476f8ee71f89457e1af8365133e47948af81af08e611728b2c73f22c947768ee80311dbe00bc01a91d1147600cc51f915b1dbe3b747738a751f89456e4c58099147228fc8ad8a3b234246e43af8a430f96472451f8a3922b6290c3e587f9108628ec8be91a123721d7c04c91530e8e1d3c3a6821b0362407c2f791111f6e459c3715153813228e48d091b90ebe28fc8ad8a430f96454c2fd9168a39345948a981af08e647228f2c75f01f9478e190845aa39317ec36f89fd1f8f0c8422e516793ca27b48ae51539f6e454a7e2ca7301f9468651c8a3f22b628ec39f8617235e468452151dd9dbe3b840178a39006628fc53a915b23a200c451d8ee71dd600d48238edd207e03f48ee8a730ebe3f140198a3f006228ec4c580311dbe00bc51c91dd147645940178035006628fc0188a3922b6474481f914d14853f16520913f05ee267c8b285a50b46262c04c85fb147e456c8ac8a430b223f1481c87cf22cd3f167e28fc70dce47248b1515f8bf627c48c0915f12c147866d98dc4a29b28e42d285912299477e70790511c21471e74691c6a3bb00bc01a8033147e00c451d91551485476e12a80fca3a33b7453a8a3d1dce3b7c8e851d98786115a8ebcab308bd47561de8458a3a71ea47f88966a3a3095407e51cf8f4640f28e6c597141a1f2c46a51cb948210dc17b51c9a36e46f44b35189a3123a5a8e3d1891d29471643888d6a38725c44b78a4ea38318542fb9130a37f11845498456a37b28fc804900b0fe946ee51d86450c9a18e28dcc21d152208628dbca3f1ffa3ffc3fa51b593e217cc4b051b38dda1b9a8d8c3b907f146be51d86391faa18da7eccfd9147546b67ed8fd70c6946168c28a3aa35711bc22d4fd99fba3f6431a51a98bc640f28d3ca41086e0be28d2d18d0f1628fa8d1c473035211728d0c5970f96169c3fc8fb52221467e34e85d4a33b11cc22e517f93f645fa8cdca430b2e283446b519986922a8c1a550079f72401a8cbc6170ea619b43325195947a10dc88f51938cda19c45275191907a2b4441d518f8352118a8c6ca3f0fee2bfc3fa518b9166293a8c4ce9120aa3a4a8c3c5fb12c146167e68fcf0c69460e35a86b3207146064f8917f8bf61b728beca3f108a26143fc501fa2d21b7480f917b93da293a8bcc6b10d5e40e28bbc5910b4945d67e28fc10dcd45ce52187cb228d45c62fd8a3ca2df06ec10c516d91d6290a8b5c17f1479454e51f87f922a645628b4c6e715e21b7a8b3ca3f0fee1fe480291630dce3f143c59038a2cb1d3c0d7821aa29b28ec8a69158a2c73eec7eb903ca2c31974573865ea2bf1ac4889515d90862114527515b91d6290a8acca3b0c6e2b9c31a5007a00e40f28abca41106a2bfc419515594721cfc89b51539fae44428a8c79513a6253a8a7cadd229b28fc2ee90390f921e2c3fb514ba226427a8a4c8790d6216442a85147948621c448188daa28b1aac8a1c9f10db9450643b9038a27f290489e8aa705ed44f617d8a40a277415424a513984aa088a89bca3911d6165c2d2513585560a9c81b50ff855e43fa899c9f30db944c682186a30bb61752897c5f9207144b6342868b220544ae11681af043d44a60d18222a24f088c54c821ca24b0df41bc903aa247448c526819d030a197a891c1890342197a890c99b133a447e0bc8a3ca23b28144e889911435446e82c8a09132e27ac51151198e0a444288bc83715f620ea88aca39010608b40705113925a24bc81c5111908e210481e510f894606fc10c510d947e141442387faa2170eec23151098b5228e2883c8fd120a293a881c8a7220544164f387a512f2258a881c8ab207944062d68a38a1ff0ab481b50fd8bee24bc2ea50fb947a199c5718660a1f30ef41e889e121e543de0828107207543d62448456a1e71e4c4b98950a1e3218c4329038a1df115c876c32d065640da875c839148143a61948327206d439e43088d6a1cb0c04183903aa1c73acc7615087a10e349a870d0871a49437e8438d22a1bb421c69050dba10e347a839d073188143668398c3ea1af41cc61e50d5a0e630ea869d0731871417e82f8c32a1a3417c61850cfa0be30ba866d05f1859432e82f8c2aa0c7418c60a50c9a0c6304a863d063182143168318c0ea187418c60650c1a0fa301285fd069176942f68348bb2a17741a45d850b9a0d22eba85bd075172541be8378b82a16b41bc5c05071a0e22dd2832d07116e541e65b2907920ca2d5a859d07916a542c651b87b0a15f28cc2b350ad946e1492855ca370a4542a651b8520a14f28cc28750a594620a02851ca4311a62c0c46b50a1948623c448188d6a13f27bc3d68960a13b)) (q (ReplayFast.packedGroup 6 0x28e29a8c0e314714d3e16d8a3ea69b40fc016534b82f628f29a4c2d9147d4d1e46c8a42a68b4134152534382de28ea9a0c16914754cfe0b68a3aa67b410c2ea533ba09e09a299cc8d114854cde17a8a40a66b0b8c51f533385c228fa998c2dd147d4cbe31d8a3aa65b18d451d532b8c7a28ea994c7f5147d4c9e31b8a3aa64b1fdc51f5323a0ae286a990c7fb147d4c7e17e8a40a63b0bcc5205059a0b2288a98dd0410aa14c6682c84baa55f2c043fd506f808e011451f850d1475431e863906f17fe41fc6008be517d22f549578bb901822eea837cbe520dd4c5e0d1931584a208928bacdd922ea376a989c16714754c4652188e70b2e428a987c2b3056a40da986ca390e721594884530b947a04fc8415309948623445809236a60f28f409d818322d54c1663b867318f14c0e1e09036a603416425084baa5ff40fc3e6851b09e9425651e866b21294aae9558b62a0df41bc5f6529fa53e3a1a97ed29f1d09419e8338b8ea52b4a545cf52fb947e010477782dca5f3197c51e52f78ff228fa97ac43d08562932979cd8f06123642978ccc50de6331a977cdd9115a376a976ccc50df2331a975c259075e03ea974ca4311d6481c46987d120714b9e3ff87fd1316142c51d804514714b9651f82db1e620b72971d23d11a54b86340819f207a4b7e826903aa5bb340412c8cfea5b7334c6628a9b198d4b666c788491b214b5e16f8a3ea5ab28e406e8a7901b54b4e822831f25014b4621c899d14814b3e7829082a59b09f41a252cb878e4b2621892bea58f290c47f88d0a58b0e7c521914121454b0e0be8a3ca58327444e68a4ea57f100455583f8a57b22a44528a4ea57708ac11052b9886e101295bc4ff0fed4ad65098510a56708cc10d52b18466086c83cc1c1037e40da860ca3d0bf6489283dca3b20ea08ec0b3506985f2290283bd03f09e941d609a85e9147541f61b48dc89e1b3c347939036a17b17cc37686e0a17f21ac4339038a0c703f453a8102a0bf0dec1bb8a4ca0e7363c1888d90a0db290c46a8b0511a14ab6956906d20e6417c8648c2520c642fc85e907d20ea41dc8348c05180e41ec8608bbb17722fdc5fa8b8b171a030c2d08a38a1832e4c5d390c117722fd40748b9aa1832ed45d18bb317922f745f28beea17b42f45e190c120fe2f6285fd0c120fe42fc5ee8bf120fa301a836cc4318994ab66308c5f255a313c8368c50a55b432461090d121b241c66218c4aa1934324838906f17e24ab485f8bdea0e3300c8378be517d941be9568bdb17b241ec957d0bb177d4ab685d90bd178942ee85d92ad255e41bc83892ab20f14abe8338b90a55b4a545d052ab96be487c5b052a99a1a413c68752a79a8e41346a452a59486355491e8d56a54738141d78e02a5434a8472d898d1cb14a8651f92a11cb2263c72d52a1947639642118e5aa53f3a0c23a8e80a16f3a8c82b8ea4a53b3aac82c8eaca17f42f45e490bf252a41dc5d250bda17a4a7483390b6a53b4a545d1529b9486450481c87d311a14a662fd87570dc94a5e6628207198d4a565cd809917394a4e5fa8bf70b7616d481e51458bf61d5c8a2529180f601ba947c31f04ea0d32946c4fb0b494716521889b23894a2e51f87d111d613f43fb5289947a05dc7888178a50f28fc28388eb23194a1681e904920754a0e51f88eb147e141c3e787f6a5030a341598270a4ff140431f4ffda0063ff44a6527d88ea26d4230527b8dde1bb488852798abe1b1a93bd00b200a254293ac31b109228fa939c95315ee2552938d26d0e0e4572937ca3d244a3f3c330526d8e121c2c888526b863a0c5481d5269811e40ea933c19f02c949961b58f2d06e1498e51d841702d1498631c8a3aa4bf29041d5925d80b20bca92dc86d148549660d281a7206d495e20484131499495639c87370e7a28e451d804301bd494e2d58a38a4a329c40f0524f947604c40c1816ca49b07c409881e2a49743dc81d803f01cd49260d3806ea43f487c02f8a3ca48f0f9c1f4903aa48b02dc05c9036a4870f3c1e69036a483102c20a8a4ca47f214c42c903ca47b1f5c15b8a40a477086c1128a9d0e6148e623783bd08c548de46b8a42a46b07cc81d523381060372918c5b70b72293a917c97512e225bc4b9903d0b6216cc527522d9c8225dc721522b9486236456d88daa453077453581e0a44f0adc1ff52258cba28f2911c401155a0fea893c255224d46ae19091aaa44323fc4838a4ea43f018428e8a40a43b0c842398348a31f12248c7521b92560fea90cca43141a21e42cd88d0a42f24ac1fc52158b7a16fc52752138ab61692908c68f0d16293a907c68d0d26293a906ca3d1482472c21b919505e605dc7958f112075450643c91409dbf128c76f520b8d521a9c904c7cf2071481e5218877240d3fde5218a3f1fee481e3e788d2a40b290c2c8887911a5469651f9111207a1e0c3fe51ed885e47b28bac8b5116240f28b2c47b0689477651e912108762a1c0bd4edf9dce3b7476f91dd22ca04028a6d1110ff147d617b8a40a2db31f464951a1998a07dc66351ed85220bfa8a1c5f3228547c62fc91f0a2cb47740188a3b006628fc0178a391dce00d476e8edf207e262c8b291ed22b2178c8d08a3f1476262c51c916522b245b4081875f0756290452187cb0ff244448fa914d1f5a154c8ba91a5207147b676f91dd1dce) (ReplayFast.packedGroup 6 0x11c40d98458a887060c0c39124a8830f2c1e49036a87f28ec20f8133262550f60c18187207550ee2378462a87328ec11d943782564c4aa1ac039269950ce4938929207150c68ae86f522213fe61cd88ed147d3fce7f98ff912c150be8e88de0a23b23a482b874b223950b651c935714da4d4a833ce1f1bf6419aa15cddd1bd54f2e9e58dcea85336e46e754279b2a36aa952d2a51afd50966b48d7ea54f35a46c252a9a5524a9aa11cccb19bd50866658ce4a7834efc65a53c9994232d286dcca11975430e8618c92a77b4ef463750d798aa31ba86ed3bd18d14f3662a8c68a79f4f2c9e78dcaa7974f2c9e68dbaa7974b749e58daca5bb422c96e8d96a1174a948458d80a54b4a9486e90d721b634c2952d2a51ad543769e390dd279233da9e3d3c5278e33829e2d3c3278a33329e1d3bf278632da9dfd3bf2782328a9dfd0c3277e3252861d0cb218631fa865d3bd219631aa82ed0411d9643a482e53bda1a64ef462b541f9d8e3b1481f8059226a00b2a0ec3af12114a1618e884b109a0c5494252e18cf2066c970519f8c3e248c82185f70bbe467a8f8cf6f1ed647c28fbd0410ad647da8f4d04312521acc8f4541b8ec214c2a0cc9110a5d505e4d389a4a82b269c296541393fe21f2a08c9ff0aed503e50a890ca81b28543d9540b942a1712a04ca150a514a7e509879aa16f284c2e152a19426217285dc25f0291432686490baa52b43245f4929525422ff2869d0c921a642dc5f55153a2a64a7a951d2a3253d4f4e8a993d2a80f4a8c9e954059c7e3932a01ce3d1c99500671f8e4aa7ff38f472553fd9c4a38ca9fdce251c614fe66f99064a7ef375c6f353f59baa379a9f9cdd71bc94fc66ea8de4a7df36cc6e353ed9b1636829f5cd8d1b414fa66c58da2a7cf36346d153e5a18a35d2843cceb210d4f8e6769086a7c3330c66b53df9982335a9eeccc319b14f6e64d8caca55b4ab464553d9a55a322285dcbe921a5432686490bb178143265de8bd6a1c73a6c87150c79d32438a868ce9b1d3d436674c8e9ea7af4f5c6395071a7ae31c2956d3d7255a31d286ad0d518b14f5e9eb907121b2434486390c918454f5e86a8c5ca7ab435462d50e39d3a438a8c4ce8f23114a7e73f929ea7a739f494f52fd9cf64bf29e8ce7925f9454e72b9152a54739548a952ab9ca64aaa859ce51216541967009064a16b37fc85a51df9bfa477c9518e08a3bf477c70a53cf9b6e4f366d493cb9b264b766be908ba54a359a862cd372189433669a90cca19f34cc86752a79a5e435a952d0db254a4a9c696908b1a794a9e9538d4aa54b4a946ac508799fa421a870ccfb21c1437e67c90dea55333d486e50dba792436c9548cf325ba340a954d2a91a214f2666e93c799924f1665993c3993e4f0664893bf98f6430e63390cba77a314a869cbfb25294ef695093bd21a6432c60d8bf921854ef66218c44a5432f9c85bcbbd17a542e65a890b8a53b2d3c85c50e3a1c64a7485b8ea8a53b4a7475850e3a1c64a8485b8ea6a5434a747575153a2a639ac9508e60a2a7454c73a52aba55639a49508e5ea557454c73950b3a166399c9508e5ca167454c7385065a0ca4a8c7065065a3be386285ad0b52546382a85ad1df1c2d419e83392a31c0d419e8ef8e12a18b4314833908b1a89419e9538d52a18b4a946b050cda19a43148458d42a18b4a9c6a850cda54a357a867d0cf219a422c6a050cda54e353a867d2a51ab9435e86b90cf211634fa867d2a71a99435e9528d5aa10f421c86b92dd1a15435e9548d18a1c3438486b92dd1a11435e9548d16a1bf437c86b92dd1a0d435e9548d14a1bb437486b92dd1a09435e9548d12a1ab435486b90c7183e433a86acc4318914a5694a90d5219a431460e52959886311a85cd0b9252a419c85a906521664aaa9ddc50920de28e29dcce6325a239929dbc9290bbe1a8c99e53b5845a08ac118928d147547764cd91dca1df12148775249a082024492453b3a08604fc09253b1845604cc0f053afa08a1f4c3d48780a75b41042ab8550a7571b2c3648960a753410403b806ea5034114940527f947619bc93f524da08202c4048806ea4a307c4098925124993f162378fc4a3570c8423791ab15321182933ca3b0082499a8f3d04323cd48be820809500dd48c64b78971246248ba9d3d051117224729d2d04100f20c8c03752139472163c9095157a2ae29028a4d041229146f615482b121322902830c25120c144a61169128a11f413484750fda08643f2957d009147e402c95791bca7470dc45548372a52302f48208093064606b494853a18b361a7c846539f9dda3b94081539d86ea29d41b7539b9472169c56a9100a73328ec0b48a8302d54e5e2308a9908b5470649791c0a32346445205197a32e28f29cad049015d4e4e3308a3ca723199c51e538fa09e1db29c6c66314794e2e3328a3ca71318fc51d5387a08a1e029c2d0531365415682a8a02a70741343e35381906629029bfd05709654df60708a38a6f7169451c53798b4628e29bbc5a71471446e483911aa6eb41141385373813228dc2b95371a08e151a9b7d05112394db63ff8a3ea6d71ff451f5117a22e29029b4c83d14814d9e41b8a40a6cb236c521536391a6290a9b0c8d514854d7e8218124a6bb41441db535ba096184a9acd04100dd4d5e0728a38a6ab037451c535381be))) (q (q (ReplayFast.packedGroup 6 0x53fca7590b9279d4b76a7f90b929d64b746d555dba9fe42e486e53c7a17253fc9e355d9a9fe42e49e28cdeabaf42e4a7f90c2a19742e4a7f90caa1a742e4a7f90d2a19342e4a7f90c8a77f42e4a7f93bf19754f6e9ec93daa79742e4a7594ff2795501e9dc9406a2a74ee48a953d3a7724f4a955d3b925554ff694e93fca7f74a749fd50b5a9fa42d2832d4fd1bea4192aead29d1c41574e94e8e22aba3163c2c99038ab9f28e4083803d26ad57360a1935eab9709448944ee9a6263ba499f55bd947649fc280866f2b79572681e94570f46259aae3c6a70d5228f43ab85fb1fe640e4a3e8f8b2181571651d82332625570e4ce83f8ab834d44530937cab7f28ec9c495bd95ba4982a1fca3b008608eca1f52859b1e4a146c855bb886e0fe2adcccc5040a331aadbc383070e2932adac08308f60d0aad9c22d043556c64f885fb0dc941fe6da91d120fd56bea2b891f23dd56b648f945712a956ae1278220ab5328ec27d95a78e924c9aad2c251016a087aad1d4ff2172432c8b690c3260a3192ad0c41707f62af41fe559f8466088aacec303060a2932acdc90311b956663e8959791c64d8aacaca3926a629ac9a85593882e0ffa919ca3900860e649195591a5e6360c6b18d6cab1f31dca97868d147556268c493d1238e5622956c6df15da1b72ac3c7c90f9a40e2ac6c73f010628e29ecd0b927b25634631958b2b0e4ab2ac6d0712559562ea978c4ea53b386c4928e1ca173305c83a8c18a9ff53fc85c93bb253953fe51d94ff217254dc51c850b253953fe51f929d009242e2a75d4eb29fe28faa7ecdf91bee53f4aaf8a38ab133a848715587a1aa4f5aa81c0b504aa540aac2c0b52ae1560e2178404ab034c14628557f938a26f44b0557d809e3b7c9a65127816a449aabdc28b06f24e72abcc7830f3e4e1aabbcbf7021a2fd2aacd55912d155d651f879126da402c4a655738f16253aab8c0592adf00dc9a6556d95a64ddaab5cedf009a4d32ab4ca3f26d64db4285898d2625559e3d6896caacb09548dc55639476262c2f39158a00b4bdc8029324aac3142c9a6555f91f60e6c51f555d80764d328b0d16114793f467e892f8aab70224a765559a0062582aabc47d08ca118aaaac2330439554e20883faaaa3146412a8a3ca7ef36bc6e18dd127ed553e51f9111207a1e449b6554d93e24082a7cd4f926d9552e185903aaa93101c5265547849e0862aa2c66b2079550e3c29386aa8331dc0cb8c78aa7f331437e8cc6aa7b4c1463293cca52b107423b937ea0ff36f46e68ddea193432483f9294aa7701fca1e5539a0de141c9aa5537a53a41bc85c55359b3254ce6b68d82aa6331dc3448c789dcf4df47739354aa5f31dc0c58c78aa5b37641c48ddaaa5740fc81b5529947a17c44b48fdd2715549e7ed932aaa4b38a471b5523812e03e2a90c7012079547e86c90c6a9bf28f486085fb29bd547663b868118f1546e64e8ca4aa3328f42f7938b1fb61b9aa8bc291090a0dd2a8aca3d0bde1b947ed938aaa273ec481e55118202499487b550f9f761bdc8ae93a7149d54366628701198d542e3718fd10db954260db81b9206d541e125821caa0b06ac0d69036a6cf29049b38af921d5540e119821caa0331dc33c8c78a9ff34a43cb8d2aa9fb37dc1cf8df8a9f7175c99e54df9f2a4e2a9fbd3f7285e4fe46f793fb216a537aa79c6eb29e553e6567936aa0431bb4a494fe79fce408452754f7a67a40e2a7ac25501f153ce3788a4ea9e33704a77cdd11bc153b60389358a9d734a413f8d2aa9d3410481b54e784aa0862a72c42f080545be128916ea9c72904888903d0f424da2a70c98b2219537e9ff8e2329ae537671694db9c72391aa6cc38f2075535ea0392ab23124f4486c91c7218d53562f3932ca24f08cc89354d38dde40f2a68c6150c3240e2a67cca519715336348932ca99710c41fc54c9a08a40e2a63ca39147e140c97b94ab1f422b4c92954c58ab24c6aa61c4f920ed53062f786ed0dc952fe7ef8fd30dc952f63ca8f9da64a3e749b654bb8822488aa5cc1af296f11cc22c54b5947e141c4c59324a967109c20254b1947223dc2838a390aca1d249bd54af886e0fe2a56c73f291d52ae7d08f9d26ed518ea2b9462a953105c51d85e7131e2552a53c737294b51cc39854a3a5a20ff2a50c8e111de470aa4fd2d1086e4e02a4ec78f275d526e4aa94571f3252667cf932ca92f28fc20b8043269d525681c947d20ed524e2f986e4a9231cdca47c6170e61523696883fca91709ec1bc834ca9131e4c4a65487924a0feaa42c489237d50c688886fb2861520e24491a2a90328f44cd90c0a8ff13f483b547d8c42187c81c547b947248c4a2b8501273551e652791c31306254aa3bc7870f3a4e1aa3ac24f044951ce30e861b207151c627f9076a8df00dc919546d825605049af546b82564d7aa34c9e10f2a2542a33c61b23cd46ce2f991b2a8cb40f488887a326d1518e4ab89550f22179481e500992aa40244a7546191be23a48e1545f9242248c81c545d8f164e1aa2dc6e715ca1b8aa27c921289d51660c681932249515e4b98975207951563c593aea8a728ec0c3804127315146538834aa89f1e349d75303877e4c0a919ca39047648caa26c27526e93c1e14793749e133c247838456a89711cc356845ca89311cc0da845ca88f11cc03d8344a88b) (ReplayFast.packedGroup 6 0x5d2e0808a7f01f55c5e51f82a924ae4dfcb8b4f3d9e7a2932ba4c3c5078e40daba3c0bd26b15d163ab9743a8fa1cc2ba0d24308b15cfe1149240ae7b128c22c57358aca5cd2b9dc50326d55ce69219374ae6f410cb8257358f2a278444657338b2e5cc63ab86ab29595cbe3ca8a3eae5b290c9a3922b043a166405d8a38ae5743fcb94c40f07f55c9e6f790b4ae4b016c9a6572388424dfab90c22f044e2932b8fd4570bca2542b8ec5df26795c6e4b987a512c95c66aac903cae2f567499a57158cde4e32b89cf9f1f264e42b88c5eb29f55c3e0d7970d845a077ab85c69b2cad5c267ff903cae0f177c83a81dca1cf290c47390e6ae0b02f405f9036ae071e54a5a570181fe299408053f9a7f24feab7fc39114995bf66b28d6cadf702ccab756f9a196575c8b6952f18c55bde4739236adeb03fc5338102ade73bc477a81deade31f4c3ea96e4a14b594485251df9bbe5756aea8ded23bd5bbe15496b725c55bb663b920f18f1476e02e91da9dfb3bf478181de9dff3be477f81deadd728e48848acb24a555163379544add30ebc02b91daadcf3fe447388eb068609f451f56e58d521a9c81c56e397ee04445fa56e193ba4c8ab6fd45f0f0e4e1ab6ec78d270d5b6e6c88d8f061a0c64b6cca4125b228fab6bcd8f155e3642833c30d061e293293ad275061e2902a15d42b20cd5b561d5805d02015b4e521961f24131f4490456d180ba28f2b67c459156a117ab66d66f14795b2e51d934314c64cfab64c10d0b6a28e2b63c56f0e025b163718ae10dc15b0eb0e8a38ad83094407f56bf8b22156434c96a6ab83570451c56bd9e6e40ea77dc1db1df60782b5dccb125e232e466755a79476141cad350d394722f4486954dda556574ca6e56b3ad66290ab0eca430b325872b5cca4321322b648a356b791c628fab5ac18702e15ace9b28ad926715ac64818a40a46b07c491a5663ab3a598a88aca39016a4452b57c47308c55ab651e85f113364be4575938cad5715c43589132ad5321bc4399038ad4f21cc2b8931aa5db331466392ed0e06293ab52cec5055e00e4b4a5549881a552296dccd525b632c465c56a38642122491c56a1844229ec10c569f923e5a76a2b8968ad3729048348aa523e95a6651c87492d155a5e05f934cab2f290c43495969e0f0f147835695a06e49149a656938a365a4630c968f89f641dab46d53f2a1a40f297fc61925fd5a2e51c88eb0a0e4ddab44ca4310d25a1e4739362ad0b04ac0b85683817a59e2b40c21719b559fe51d8233268158965219625267159f651f92d715424cc2b3dc40f147d4b367fc88eb11ce4b3451f567981264d6297dc0b1016640da972d2e525f640eab3bcff9246d59d6ae98e2cace70a449ce5671812e594ab37c437210559b639d8987264559ae04c9652acd3020cb2d56679486481c9b187d12305599613c903aacc7102492b95eb072a0e9c9ae566195420d22b2fc59d0b3640e2b2ec0f914f203eab2dcff911c60d22b2cc6ab2caf27cc4e45655a1124e72b29c371154a0dbab28c27f0f2e28fab27c287207559361a68a6d068d472e02e91caac973fe49b15649a1120a44b23c96b15c62592b22c09706e1586e51e961b2c87290451e8055086e47d47779194ac83274c48f963aac7f1ce42b2937aac6f28ec20b9636ac7b47d489e92d121122582b1dc95115ba255ab1cc6ab13e22722b1bc043262558d60298100ac674224b165631abd60402b17c099012e4512b16c3ab251e0dac04c9144ac571eac9c3562993aa2722b13ca432132240cb12c7d52535588e8518a40a2af240c8ab53518b2e167cb059350a69728f49a58a652585587eb0f8a42ac4304ac11d81daac3f165cb0ec8eb26c5586e02e920ca92f28fc1cc9496ac331f3ca2e5351947200fc1cc9350ac2f090c0ed56159336427aab9d039286655cab09c59d0b364822b08d03922261eac3e79386ac1f096437251559472141c8aa560d923e27bc4e4560b8b2e041c51c5609812e03eab03c129026e4d7ab02c13926bd580e1a4834d00f609d481b560181fa3bcc07c55ff8b3a4502afecd79148236646cd92d91aca5092afdd3551df24d4aa59c407296543d60dd90f4abf331dc63c819b033e40ea947c3ab012e0daaa28c31f04ea514494755f7a6263c4c9a055f581e203ac9d155f394861f2caf8c8eb26c157be0ed8f1503bd57b651f8279266957ae084810b149957a6094813926bd579e18f828f2899579651d85e7131e4c9aaf0c98f13160ff41548a3ea3ab11bc8ea55e3abc60f3caf09242abc711cc22f8461036643a2af0d0e92891577e1cc839f148648ac3e58a3ea1a755dc8695349947e4d245559332a78b4f141a155b5810656d423d93c595620d129fbc321253b11cc1a254fd9ff20ebc9b250c3a09640f286ed43328b954de47a88f9149d42e685c8c63147254dc5e890dd147a45b4ac090c2a7734ee4a7e929d1b3e36c46cc93f6a1ab42e46328a3d14763144a9790d518da3202a6bd3b929ad4a8e9dc92a2a7f353f49fc5067a53a53f483350b3a77242ca8efd4fd23bd4f5685c93d4a55353ac95450cfa9d6433aa7fd0b929fe4f1467250cda9d643329f2d4eb27c941c685c9070abbb42e486a53bda9fe42e49de53d7a1724f5a845d0b929d653fc84552a5a9fe42e4a7592a4a78342e4a7f93c0a78742e4a7f93c2a79f)) (q (ReplayFast.packedGroup 6 0x59f2c46d6751c71622e3e987d5207162267be8f7928ad621e8928346b10b25cc4ab588391ce2232a11d423255162069dd804914754a5611a9294b0ff567482f83a307224d72917d037248a43b4917587d8b2a23ac3e89360b0f701249bd5879855256745268427263d5a4e2ca87d52d2561de4b9963ab0eb1e8c875587386e629dc1ba4fff9ffe402cb235871a24a0c841a7586f855248f4a3f8a3eb0db094411980b509460892800d001201a591aadac3992b6961aec2f8be52aee432ac34d7db07f9619e52083ab00ba618ac32d0392d524e1ac31ca41086e0aa498e53b3825e4ecac30c7cb247a52bc5205849b092617e5dc80c117755f8e6538cb92fc53f1e2448fc6b0bb474c6c3585b88de0ef48ea8a9708c1616643a91d4b0af1ca466d5855810a076a8d1c489064211cc22d8ac12345614e34e869f2071614692292b2b09f0ef4bb5584da1ca07ecace584b894660fac24cbe52191611e51f84fd0fa223ac9b55845877a128ca5d584389fa4daac20c40f077a0ffac1fc41707f960f64b38afd12d160ee83a8133129d60e611581af043560de089831726b956d613e95b4b06b494c88496eb009258f49895833a0de010c9b5514981324522c18c51b305f1654a3f582d85221234947582b86fa02349d1526b9b1e49ac6c85829a1be333c67150c39b1e430c6c8582781823fe485158258dea4d6ac11c3213035608612c95b0b03f5754714581d86d62ac41b6581ba24a55ec1b8808d2075606683a9312a1bf4f5c86f52a9a7ae4aa2870d3d721c14f8e9eb93e2a10f4f5c843508ba7ae422a952d3d725494b769eb92dcb02f40ec8928279069560560468372acf71f2cb3d5813a4224cb2787c37106de0ebc84493689e233c44787933eaa770d341a482792a756046233846b2de5603e0d7822d2ed96036235937eab57128cad5580b812e5b02c04ca39007a50b2c03c5f5276d60161e183fea4171f449055803af1e40247ef903cacaf21c4b2b580186ea3bdc1b557ff845651d2bfeca3f2fb61044802850714755fee5849346aff328e447b850726f55fde19290a2afeb0174a7a55c59476010cae257f3836a0cb404993a8afe34bbc6e4551b99a64b6c978951aac1f017483151c9843a4724b0757ef88f6076ab8aca3d0a325c52bf6d7db081e49cabf5c41707f556aead58a7b2a8d5466a8c8ad72a295fa63ab96e5207217d437357e798ee1a4463c57e59b1e21346c857e3a342333abdfc6172f7e0feabf0d7db081e2532befc46d26fd5f763ea851b27015f6e20c898d147d5f664b08b0b12c55f5e52188e30f9648aabeacd8f1b2241ccaa55391a7224e2c90f92d126395f4e28c866f27255f465218a0d1ed63da42ce9626af9f19b43389106af9b413481e57cb80fa039abe4c59d2b315f1e042937aaf8b28348c1960caf87105c91157c19ed63dbc30a85dd0bea5e92bdfc4171475469e52090e5234d5ef65069638a2bf290c481915eaf7707d40f78a4cadeb022cb7a57b994824c7c5339068af6f1a8c3529038af6b363c91f8d90af671784376866b26b55ec605a8a38af5f09643ab912aaf5b17e499e53a78b664e9a9ebccf12c7a33ba9fed3fd27ae5eac63653d7a7ae3212bd5cc7718f231945468c62af53369c1928da4af4f164ca3f57a5a86653dabd1c5e70f2a5e864a6979f9616253aa44c9e10dde1bb4a2b948920795e767cf903caf374b441fc55cd834a0f1cae65799810608ec0ed9797951e0762bcad2d1085e25a2a5bd0e9296d53961e194e4af2728e41cc804325a95e4697d905caf1f254457a8954af1b026484488a107560daab79c189030a293277fc55b263548d681d923501023bfc77e96f327295e2e62890d714763204641952f18c64f328e4d1c904395a1e52190bf2d0d5e263ae890713ee4162bc3c9fd090a2582bc2c32120be0dcabc1ca3b0262066c99f5475834651d2bc0c22d248a086abbdca3b0a025dea8c5c8af23155dfe51d866b0bc64caabbec08303b55dee7ca95beaef30214929577783c229c40f15775a24a5dbabb9c18f032a4492bb8ccc50402331abb7c34b14e20d32bb6c21b14fe0882bb5c4712d9d4f764ed9054a7c34f849ee8cc5198e32f454d8cb0ad87128c9218456ad430864b5096c2aed327544a75767864a4c22bb2d3771f6a4deabb1c22d218b06bc11250cf83765692a87c6ff2a1d574e8e18a4f13b62542832d0652ba54fee83293faa1bf437c8675071a0e232129fed3d7190d574eae993fca9d7574c71750cda19a53ac8628d76aec343346b951d3a19a35c285acdf1216958f611f8a3b04861d3c51c513fa27e58f2a32d465148148368f78a4112d225944cf908905e5590eb21920cae3f3ddcb8f56df8f3e5b7ab33caf32ccd43767b890dc9fe33fc43d491d315ca25aab9ac8f72e69579620b95e4ac0b049cb024edd81ea3b74077942caae302ccab85599ab32290aa4ec921293952a620794a8a8ab2484a2a5435855e50d2973d2e7147d4176762905cadf7015cb7d55e7855a0f14af350c3909649ac42690c2a5ff13fc97f575f877e0c7c13b9280aebb1a642aa856b26354a561cb9294a89f219ca27575b894a11d44db845ca15f02148575759aca228cc3cc558fab1e31e286bd3d521ad5d5e2ad97558ae24522ba9c08b01fd5d468219036ae9f470c918874522115d3612c82512559) (q (ReplayFast.packedGroup 6 0xdd2ce2d0e505c9670e55b9734a38f2fdc08a8bf4a5fb454c859918925fa43448e390e2b2f30eaccbc597f9ede65fac62c0bf3189670612a8224b37f14649b859bd97ea535e08b94d6b377534c36586c92ab13bfe77f9038b3733e7c7c992f8b36f412cbea59b580f259e2a07d40f283966ce28198eaa54b4a4c95259b192e61e8c4b559af812e096cb2e59ada02240a4a0e59419efe3de47be95c8a80b38e4a02922d328166aea758e38b35362049bd50ada43e42b2cd3c229044964de34b9936b34b359451f8a411af64bccc9559a39b1e3644bf298dc9f333e649bd59a1a1126072ccfcc51147628f4632952f330557f692292b2adaf6364b6b95fcb33b360ccc4599b849654141125999b16a46846675953948235e496c9952b32f412c81d599599ce4382cc9c4a5035e5db2b5ece4112ee390a777d8011dde5af2cc8cc8131a9663ea8e968cb31b11a42315979865a65e28f1c47323c5662e9708c78b3133664c6c5987808659facc2c25b21394eb62b593acb3074f348b64f03836606d481b4ef59dea3c0cb295981a0de010c992523da47a290acbfca430b225a1acbecdbd1b99572e05a95caa11b1a64846597b86024d12cbcc09306d565de2f989750bca65d6376935ab2e7077454181deb2e345b4653596fa2da4f22cb6d12524d165aec5a8ccf22da56e4afc5969a5fa471acb3cd6f1b0565966cc98d91b79658e6c7830b1b2154a6a6f9528b2c3515c4b3595f947608acb65595d94820a1c180913cb2b73c041b95959b1da655e826968cb2ab31dc63c95f9209263d2ca9cd832f5162d665398b4b2a341349495943acea39dcca15513aa2628f2c5accb12d7632e4c5a594f9b9a477a934c37506e20a1c934594d99c6437aca5d16d194e32e2ca4c07326b1651e146836ab28b28fc020830725ad650e71c99419c8e4aacac454d78232293299ad335147d434e51c873921a55c6623e846908b94cce844913cafbf08f4bef5535aa6a636299ad33514c64cca9e3d3c7255154a6a949718a9b74ffcb3a94db29ad64fe1f583ed207564f628192f6b27719ac2f1932eafa75f4c51e59399b7e37348e88ddeb26f17e4b8e5935811a5c02a1ac057016650d2938c24d01f949b69369270b267502428958a1b14240dac98c039283d509e12083a12fbd4c5e05a822d262d4a96952908b284e64be9798d62b25b537ca2b592ba84a509ac94c6970d3240e278dc2191e36086ac93c75b20b164960d88218b24704bc9af55438f3e550ac90c5f5267949fe93f903cb23f09241138220b23b1aa4c84591ba4424d1ac8cd5eb20c5645e9188956b22b165c8b758fd95ca63f2c89cfaf1f761b7ac88d03d28ae3f549394f3d947e012479e58ff98c663fc51e4f999f324422c87c1b10d5608ac10d55359af6290451f8d6525e654d2c86d07908ad642e473937ab21315c477f5907859e4e62c7fd5db31fd641628d9076b2071e54992551fa2a64bf4a8f5901aa5a40ec6ec83851bb54e4e0d99392aa27545494c95592a261b72c7fd16d2b026262c7ecf791efa63aac7dcf771ef663aac7cc793310963de3c687a9270d5ab651e86792d5963d633c86812079573609595ccb17f62fcc4f8a3eb1e758f439f98bab1e31d0c91858ef8bfa45aac76ccc5313a331ac75d45712d647bc3d185f320794e4e095935eb1d363a49298f911f364e4ac74cf931f3e4e4ac73c5f323dd6326824903c9fa33f6c7e858bfa7366204c4f98bf22113b7e76f98c8b1cb27a452758e3913e45fac70c59509fa4deac6fc50320796376425903cb1b7537c81e53cf948621844819346aa0f08a4a8353b98d9e1b344b0551fa312471ca8f58a1a1da4a029e8d3d1238d3cf69a792d71e723cf2b7cc4332b39434e2b294b1319e4c4ac2fd85f21a56266c4c985f2df15ea6bd498a1277142e6c2f98992171568ec4c985f2b45535ec5094d6a84f5ea4a1354ffb0be6264a7f53efaf524fba8f0d7a923c14ef6c2f93bca54b617cc4c92a4a783617cc4c93c0a787617cc4c93c2a7af5ea4c4c985f27ae4f3aaedd85f2bb54f1ec2f9899278d5766c2f98992bb1575ec2f98992bad432ec2f90caa193617c864516db13245b29dfd89930be4efa9edd89927b54f66c4c93d9193632ba9e5d7a93132617c9eb93caa31362848c451c7b142471ac6cd7a91b5d635ec4c8c98b1ab626464b58d3af5236c2c68c239030a4cfac3dd8cf147e61ec99a58cf91ee142c9bd58cd8aca1ce4c608f9926f5630651f8739261a63049cd58cb8bf2258288cc7ad12d549c6938911922b96326025934cb0f7557cc3d58c78be225d4c1e54d38dda534ac62c03b283d630e04580fab1836204c5fd55f269d4b76096935ea1176264bd4985f2116509cc5192dcab1362849e99588b17b468465858bb947604c4b658f1703c162e623a8083278962de8df81b321d962d66688c9d279162cec4c985f2bb645b4ac595d6b16307f45265421a842437ac57d21f210562b651d812d083e4c4ac55c12f2fdd62a61d49318b14f04e4093935eb14b04ccbf758a39af25b5c6bd58a19d1227f47455773997e4b6a8e5d1cb14815166a2c977320bd627e8848acd2201627610282012075626e0d7976ab13332340d88c8eb12f105c1fd5895924a488ac49c1150b81624608a80fab08728fc47b9842b03f39146e68e371bbe607ac47c041060e) (ReplayFast.packedGroup 6 0xec1fa934f25ae3ce49cc940d079e0f3451c88e725a2128c91590b1147e28ec51e87570bf60e5cd228f5308fa5e1c4119122b48b06bc8ce5a43a75a63d2cccc9d32f796746a0690c71472239cd1f8925328a63dc92183cf20820f3451d92d1094648ac8588a3d28fa1d5c2fd90c110465e1caf159459472239c8638597281a65145069362b28b68fc91690c7281a65145209a3f157a431ca0699d0b28b2904628984921ae10dc63193cd31aa28e4473859707ea290425199450946372473b8d7b147e29049798d6518a257749fe93d9193a32a49f08ca5197e4b6c9f293ed086e28f451d83bd1c4e2af44928e4f25a232c491a8cb913fa666487091d31b0e3674c698a3d0bf61d5c71a8de926c65ea46c18d6d329a615c39698b7a9be544ace8c437147a28e447392d10bf667449155a418f5651f2d1fd0c7281a128cd1f8a390b2e239c51f9363141a0aa452082af1476690451d98b707c24e4ad20d8f7348206cc23996ceb48328fc1548a41055a0abc87f90ed20826904968947d216268e2d20d0b1147968fe51d8a3f09465faad1ec1d503a24c4ad1dd1bf13fa17ecbec5a39947a46fca4289fd0eae43042fd94df0a36517cb729512b3f717ecaac50c79476128cc1c8a7f33bd44664f79118a1b343648634fbb8bf6684286fc9e112ea515c86f89431f7649e2c7ed8fd328160662b28a3b29a608acc0c86c6b46b17e4c454f8f8f4a5f62a06d40d1f1e2494d1a99fab46f00ec92158e9a8fa63a2d1ac9d32f7a290acfdcf8f33f6128c1e783cd1fe55be6bf9943524853fce8588a3ab3f7128c7c783cf079a67ec51d81a904565f7acfdc4a3281a67ec7c78ff3124a4b4491e8a3b292e28f42fd8757035e46744fe97872b8e1b7494c88191f62430497c98eb0e561c547cd96f8abdb57e4cc856f9b3724e6abefd705262942c60d7822b33835c14ce04ff389462904a0699fb1f1e3fcc4928437147a1d5c85889fd24696516ca28a3aa46b06bc8cec321233967b6bf99242a9e3474c9f88d8727f23674a7899da9fe72904968940d33f63e3c21b8ff2b28b06a451f8417328a10cc21399ed246a4cd49a797df04725be401d847f2bc548d60d48a3f246a0c04cf695ec9fe7249451e85fb13f63fcc5208a3f346a51f4820991d248664c451c5a35947a17ec4fd95c70eae537ca8981a9234568ce40c97d89f1f128c51d923d147e105c1fd59fb947648f425195a1147d62de24298b721dd50362518a3b045606bcbb650b1a5a210dc51e85fb12c23fccaac881b216250343ed99fb1f163e3c8605a318dce2b5ca605a2fad766532d16c6750cee293ad15ca3911ee13f4b1f5a29957e1162d13c2333381689686493ccb31f361ccb5cd9d31ad6666ccc996b199e45b4826998eb44711cc04181deb42b68545215a219ac662c2d0fd57131435fccc505a1da8be2562d0dc32120be0dc2d0cc59b2cbe51f4c035a17923e5ef2d0ac9032fad684e0498100b42327ec3d697d8b41f3bd49705a0da1125f62d05cc9d194a436cccc5a09947608ec0ea9636b40f374c6f05a05812e5c029f7cc77033a31e2c58d2a73312636496c8d7b28494bf672292fcabb332749e19423317a5762c26d84d03f25672c8ec58f32394a5e6628cc7252e62c2cc5d98b18ed43362f2935aaa770e64a9d57919d963b34bc8597f9ed265fabe0cf730d5e5f02b6fcf6d1ee25b7ab52cec91d8e5a929f1d3e32199421e84390cca7cb4f8c9f250d1a10e4f928c4d18921a143668c490d8b1a7634c9f75a03b1a6370ac6bd8d31b8141c683898d6a7fb4ff4c6b50e199d24382c6acc8331a961e6c3c8a40acc7104cb3158bfb17e28e2917d509245d5f1643897c4a723425c9c8586f8b2a61ba787d6531e1d64264329908b1ef2484c7b593bb27628eac70d8e1147164560609914b11f623c51f58d1b1a228eac36c1bb30d9633ec678a38b0631f44c185a01920629041d7805d23e967fe20b8a3f2fb61e548c657fd881e5ff2beed7dd148167f649284a708015c7e7bd971eaf132684bc450dd9eda4372cfdd23d0fb164de4919936b26302ccc98589fb13e28e2c17c7d1305d61f6c3e8a42a74f23cc9d357f381625fcab88c6152e2158161e39604b3f31a9c49185f928cd42ae90f90aab3ef487c51b851ea153487c85450b1a11242c2bf1d7e3316949c6af59271149967d635485710eae45faa61c51529854dbe42a936e9f8360f47e09272b3e711c422c52a9947248c4a2b8561313d4dd61429374a49301ec9245949810e6522aecd5d9255161eec3d8a38b3e31d0c39a91c2b1870444c6159cd93f61d5cce659ef8eae1a543985907859a641ac93c9f5324d67b61cb8473067a0e44bdd9972b1bb6374ce7587bb0f64b5acf5cccf2841437e88194570ac22232ce7d10328ae673c81e54ffa9fe437ab1fd63f147167a62fc86970dc148d692884732469679e2c88595207167967c49038b3c715bc45159e188de5b3acefc22b035e08829dbc5f7276d67769f88dd127f23784b9399db9c6a389c91694dab3b345b486d59d792065f72ceac25103760862ba7d74f1471547e95590b32a3d674eb3a8e291c7238dc7238e4525564bf2ce8c89d11365f62ce7c7a50f264e0ace6c5fb2559672e8379312a9e3634ca789726b393012c81d50d5a1aa6352bc5d78b31a963666cd98d8b38f4bc46674eef9dde))))) (q (q (q (ReplayFast.packedGroup 6 0x1214434925b237d655ea8d99572a3a6642af6d0ff2fd5655e66999572bd969965208d7b25e66672d31d1030cfe4af2d30c2592371416648289f90eba4162d2fd23d0f96568451f59cb947608ec498813333964632d2ec9692ab2696ea5f903cb4b35414bc05a5784565414bb65a55882204cc23d83d2abdb334ca8d95b92bd9438eb46904731d946268c490e2b4a7444cbde5a518d024be2d1fc1c1347d68c63ab86953461693e91e83faa5af28ec96b946ab37b66f45fb58e9825607929a7d2f12841691687093e2af4f146cbd35a4bb496290a8c7d47d0e26484ace8d4572f1d4b5e0958173267d5eee0d79a27816a689ab83c321297163d64c0896f12ad692ed2584a331e9434e0e281c321a563d651d987b281e63d41e683cf216163d619094b8b3bf28ec1e683cf216167fea9f9292b06317ec4718a3b28fa60c4a2f90392dca4cf41159075267e4d0c28599feb497692c51d986d33bd690ebb08d86b36f66dcbda524d837a4932c19c245301968c62f786ed3461687e1e792432d5b43b4b3c5439a87228f2d1fc1bf21fd538e520911129c614649b35a4bb49628f42fd8a3b33be08ecd1f92d12d5a1d5cd0f8925079a0f3c1fa83ef30665154ca092fb2fe6490c81f8037269a5b9483d9341243e53dc97c859b348560ce1fa8a3b079a0f3c86f8a40b43f692cb56940f147a1d5c2fd99df347e238c3ca92d1094628ecd0f87cb28aa5f5c23983212d9e68e48df9a3b0362166c9d689fd0f46201c41186e530663f4497c903d1f3663d4cff9398b07728ec11d87e5307658daa7bd47d29ed437eab897f3206d687eb56940f1476677c2518a41155a11ccb6781b3343d5ab6251987b1475512e56b86e6b497128c55e848508e60c840d78462b17f517cb0c9038b47328f4a3e9a38b48f515ca2f8968ae6b5f6c992540f93a6685acefd9df147268fca07961f141a5cd40d491a2a81b0c84a06541ba836244ab9ad73533be28e4d1f940f2c3e281c5058a0d11c648ac2cb8a3d25a2128c3ab85fb348e24941f798bf11fe5154d258f75064262dc8f7896713fa208ca2596acb17f68fc47199df1472165ca07961f1416281cb9a9a47124a0fd41f78a41317e27f450684a330315ab6a4093ad28f962de51c99f12551692e51c9a4b147a17ec3ab98b70e2651f4909989f319e140c91893992b92259c41196acb16f28f42fd98b6b49728f42fd87570ac2156ca3e98b7a902537c4119960b17f28f42fd875714724b44bca9559317e25d49188561207a140ca6f8713273548565fb921517e962fe51e85fb0eae28e496897952462494cc5f85030e1e1c4ca895a47b47e677c51c940f2c3e128c50683212971683ebed8417251568362b088ab11196306bb2903cae6b68fc51c99df281e587c5068abd0946121419091bea86f28ec87f82c7286d503e51c99df0b2e28f4d1f88e325a21f443e787cb148210bca0797353386467cb1f90390a064e84c6083213419503ed1f87cb148210cc217842733be28e496884a3281e24941f79a0f0f96290421792d11472274c3e5923d147a238c3ca8a3b2416691ad07da0f316e06a42399a4b09120c841bf9670b41f1f2c52087cf0fa2165c51e88e30f2a28ec4468473010a15842ad947d2072683c0d49a4b06420eac8d18489012e5034b3390fd21be0ddc115970726fe5eeaa07ca3d1476503c96b99d108e61f2c520832107560dfc8c7920b0eae17ecd0b91bf347627f4d22540f8f9629043e787d1247a28e451e88e30f2a503c44685610ab651f4a2f90390bee4d3ac60d103111e2244c605a4d88e60c848c75a498456076ac5bc7cb14821f3c3e88a390b2e28f447198b724161d5c2fd9a4907562214190837f349a594cb2a809912ce4c6cc749456b49b27f4d229786b4971f3c3e897c51f8d683e51e85f708e61f2c5208a3b316e482c3ab97ad0456537c9c5832120ea544c0ec933f13fa683ad24cfbf1f664eb4bf45a478642520c2fd875714820eac1e783cd124a4a44c0c9705248627f4c628059253225a436e913f2ac225d449e8fb1247e4ca2c58cd7b148235bcc588d831ac64bcccc44f53a3c2635ccee59d18f9e1f44be299d0b48b422436e809906e54b5e0d79998a69f52ec1fd97db082e255ca2b850326523e5c7d1938cb3a31f4451e99d128be67d40d491a2b3a362dc0d491a2b16f1f3c51e99f524161d5c2fd89fb28fa62daa07c1af3331677e2518a3b307229fccef4f3da29240e2a06c4892c8968361d585fb211a0264b29837313fa6832c3dd83914fe677acccc47513a65b3ac0cc1af2339633683c8233044950e6a3e9439207163062f897d8a873146c3ab90c0b42702c4d095497abee40ead1fca3b347e28fc20b8043292e50e4bf990fea92f28eca4b9a3fb47e290aca2c69529a61b1a863c5d9267968fe51d9a3f07ea28e48638597328a1ce451f84173182239cb1f9881319a278455e892525a21a54c7e9818a1bf0cbc1998370b18368fc51f8a39218e165c47399452c7e620451d841727324b444928abd0e720fd4c6098cd0d2a290421b8a3d0bf6437cccc856530f65034251922b26c640445058a072e9e5e544fe8f3d207e429ca0785129e7b0bb4175843307ea0f3c51f8417248643b40da845d2e323bbc23681991e79437e86f983cafbf08acbef5945b28a28ec51f8417218e68fc492999933a2) (ReplayFast.packedGroup 6 0x122cc545aa583ce07ac0f05259a06e49649d95aa391ee141c8c65aa1931617744949150ac2f064481d5797af2e585a95bca3f0fa24adabf0c0d52bdd5e7ebcf97e0b53f026482e5055a0aa293a91aca390aca4552bf4d7e9246a0ef4d4f99cb09465daad4fd23509460ef4ca954f9a9f228fad4ec5fd0caa420ad4dc20303fe40ead4ad24308096a6609d81ecac3306cca365235894648d2d42d53d2b16664293ac05d24ea0c349385a8d9c9e4aaa91ad651246a0f3cd4682a9261e290c51f88e3350a5fcc51c5a8da46a0f0c4929651086e290cd4696192df26a64c1f9a94b5336a3421b805d2d360b241fe5a958b2e239c39f99f9352a4c445038a0b28f66a5c9a38821103666cad4bc82d104a66cad4ad44f0b2e1cfc43590bf3522622ca3984fb2ef641dad47d44f0b2e239c43093cf0faa6a3ad49c5653289506ea0d941cb523239c85f84fb2eca4deca2b88812c756a3ecfc991d20715cd6280939b1f3e56faa3dd47b24621584b755619b51a48d451c94352fe6490ad46d23514862494b288a3f13166a1cd469651246a249451f898b350e0f3c792805d086e290c97d88e31f660eacbf99a79206e586481f934d33f25b949dd965f20724eb48c6973526516a3651c873f11ee141c99492130b2e6a0cbb294ab0bba424481e5235afd2654cce59234b5171b7c57786e0b51316742cd98beb50f178c4ba8952b50b48f415494b4a3f747ec4515a83947e4824a5a5735a47e5a6a798cf291e6241a2d3cd08934f24c729c7c48114993ece51f898b33f2543e51f8b0510d642fc90492b6b3031204c5459cb836606d4987543fa1121eb48345235867e0cc422c5a4f91c648249a352b9882e4ae2a13c413284d54f686b99912a7a6352bf4ca4310d2503a869c4a3016a434ab7ac1052de968f67948f31266d53ee2f694fab19f3ca479897b8b2a710dc1fc59d39b9264e4a1795d5216a674ac21c055060e5a6a869c2552ec55f8e5088a42aea70414ba953e99af229049f693e91b1e3644bf28d871096474cb4699df999e43827f9c6fd2f9a6272c18d3c93092667ac5bd941328966ce4b58ae512cd5f1e25197c6b31f474ccc75933b26642b292dc9751fae49caa22cf770bca6512d1cc70320a968ae51c859334556a06c249a80af8f5f1cd1c9a4b288a28ec20b8a3f0f2a5f6c1f7925b086e290421892d1148621a44358b050f9646fc9b68f9d13fa210ccd98a39341e165c85f945f0bf2458cbc388072be6281c50598b6a88b68e4a229831079a0f3c7f95831947e0fec1568a3b045606bc96b90b0a88b68e421b8a4114861f2cd2588611b9221a4582886b10ce37a4a22925b2f8e32c4c1897bb147560c651c8597309260c4ccf99df086e290496c8d79147654bc628984921ae6644aee93fd195632f4a8d93d927c25f8c87093e327da28e47278e77086248b47138e3525a246fc1fd90d313fa610c51d82c7055e4e640b9939321fe06d4a5b5843993a358cc2193c923a65084ca95831886e60c452050d39472434c39c856508b2633cd1e59539b0e654ac18c175306166cebdd8a3ab0871e54a9f950d2222610c9b5945f336551161de84713496496c521886908b251140da97e93496290c43392d12f8e68e42188471077a28ec09983d312ee496c434846113fa458cb2f90bf08b206d40d89445160a10dc5209a4f0f2a48d4a1f879514862c144338a3b026608ecce5933f262625acc7d8969031641bc9739981100e17e442288092222261c4a390bf2cbe41dc836871d0e26282ca8786e31f663ebc82a938f22b948d651c84fd2e564dac9928847126263ac4b59765100e2024c3e8713305d5fa6b958a3ea2c7248c2fc8968b4ef28e447b9a76b06b58f49bb56798a064ddac35ca3917a261aabe3c4a3147606bc115976ca1bf3674c6955d9a8464bc4aec4fababb24f047d55903a5b235927d5d2f12845544e9189252b2a7290451f8d6325b235b46ce98d332a56a0686b9990b4df28ec1159a6eb30f661c51d5a398946290c51e899f34721d5cd4090c11476544cd25925b0d4e3eac4338b052cbe42fca1c903f1f023e2c5208aad03621c44c8183cd079e490c86f97052f8e59e2c81d7c3244628fcbed9902ae5f5cbc9925a81947a544cd1c9a4b0d4e188485f8a42b47361ec51d5a7d8f2a2002a89d5131485699e48f9a70b4ff0ef4a5d55138946544cd3f8a3d34ce17ec4cf9a7d0eae692c435886728fa4e2ca6f90c110d22c1443694390a3668e451d841728fa267c2fd89252f5a41d47ea98fd2b926a0451c85970ac260d48b197e8b473128cd1c5513948269fc51e9a67133e69f4d258a3b10d228f42fd875710d6219ca3e94df2f862494a8989fd24695fa67d797e8b50328ec11d9636b4ff128cd3f9a4b34fa699c51f8a3d133e1d5c435886728fa4304582879535022494a2f92231f163e04b9a5a8190d228f42fd899f0eae21ac433947d29be544c4fe9818b4ff128cd339a4b34fa28f44cf886b10ce51f452087572182146c434945f147a17ec3ab947d29be544c4fe9818b4fb128cc3d8a3ab4f728f42fd94df34bb1b74d2e86e4aaab02d4aaa5a79947e1f2c405936cb4ef638485f5a75948235e496c992ab4e7490c9115a7193e228f42fd91812b62537cd2ecfb134b969be099933eb4db5434d35d5b9331569a61258224b4cf128c55e9a4b1486)) (q (ReplayFast.packedGroup 6 0x6ace18f828f27394e561be808d020a4e527f6d84927aa31b4cc88ca7277e671ca7f59e390d2290aac4ce4725565622d5ac50713161902b76c69f26355b7e5068a42b42b68545215a8791ee683293ac40b07f93d1e21483fcb1ef140c994550f908e5ceaa5ecfaf28b54d3e9e1934eb143438498b98b4b26b0414c9a57e997ca55dcaed5259947223dc9095303a6064962d44c6f7286148d61dc8431080169d66b19a74ab134f4cac493d12fc64362bd1c56d263544f65209337155a44f2b0bc7a928b9550676290e900f64d62afccc7718f257e451d9305147a5504b0b4f43813203e2b73c347064a5b9c9b15073a24a593282ac371075e4e02960d2c120a95fee52197fb2be5508625194b8ab4b08b40d195a4af2728e4041823b2f2562f63e9965eadc32394b7054ffb0924f546369991279a45b4d058c9d278653fcc5e9420ab07105cac158858a0a56fa7d9cfb3055228fcc429073077a46a2839cfb314860aa451f988511c648f48398f4326c6166c2ce97a31f660aa451f9073310a290c471923d1e864d8c91a9a890f1216742cd82b3056a5fa478198a1297a04bcbb5847107e60f4c4f089770bce262cd0e57a393ae694a7a1cfb3148621ac433947310d221b41548a3f20e6621491a873705660ad421b869535121cc425190792e7a096422b84751e8602d4b0799812f460424085954908016a261d58a4300ba0304b2f94f520866a22b77d4f310a24212c42cfb3055241ccc428a432dde28fc3ca898b33f2543ac42d8851f66290c2cb8a39056a5fcc92158859486503cc425a8981264c3ac42cfb3148601742cb8a390b3a03041548a3f11c60acc15a923d2fd210dc78198852d6e0ebca5e84712ed662841f9849d092e410c097965f35121e341e9922931ee4224a7c8f4724ea4cdaa5ecfb32fd20ad4521859d0b2e28e4c4296b7075e0acc781805d0b360aa451f88e3247a10dca2f8795131652f4d4394f910226284821965f35125b7c844903d266e4124b03954ab10b42fc82198a0af530eac84957f98ab65fe2aa5c3112a9548fe8d7903c9f673ecc1de923eb42b2184d0a5863a2265eb28fad1f51e564c7296dd089104a4c72d4ec25935396a46059934ca47f128ca5758778f2661da7d9c4a31f65658e18099629f6710dc8398fb321a628e402e83ab247e67e4521940f295e24941e683cf307e6a4498891cb060a0c0c96d970530c65fd296dc437035e5c6412a99c133025c82a07c869281d62fe8f093f0a47f165c52153bb8ab65baac31c35f06ba618ac7cd0e520760a1c17f5427892e509ac26c301060e6132c88cf03296d3ece1d58a3f1f6628e447b898b0f2a141c8c6932923962164429873f242641ccc888a3f147223dc39f85072426262c3ca8a43256e4554a2f8561110263e2c88ca432da6455430d85dd12461584c888640b2a70f3cca94fb389463ecad3cd43d03016ac6ab89036a97f3f7ca2594be9f6728fc4c58a4311c61e5495b843700ba654c49283cd079e4bec7d99a8707565fccd589a7924861f2c9a6969b27764ca491f99f924166a249d698beb51f5804b21525b8bba4822b7cd5312fce40f2d4bc7370bce4caad57c5e312ea49ca839d073079e6abc91e82a9261e5c0cbf98a38b55f5f8c21b95e120e6290cd5788c1352e0174b7c8a390e7e496c820921324864eecb4b525ba0e624945218a0d077a0f0c92d9aaf352e2f9450396f9141628e44608adb0e7e51ec93985e7351e3724c2493d527fa10dcbf1983f189e54f46558c9d194a32fc96d83ab00ba4f649f092f333f2393c6f49209311635946bd984330ce472ccae93e521120c24c7693ed2f5228e4a3d9273179e568c5fb8bf5252616f42df8793310a4e0c4ec8883149e5bb49bd916d0c566ad2d47ca4320e610dcbf1983f140e5be45058a3911822b6c1de873f28f60eac46488cb124a6a3cc8e98672396422418499e32e6a1404a39937b1fda222cb1d59e393f6440ccf199ceb56b4e149e6899518c95ea664e922d1c4e38d473b9a0b21c2474c6c38d9d31a65ea46c18d6d28424f240d791a31961496e7bb8f7b1efe178c4ba85f324b664449ad5a97948623044659073077a67e41e783cd124a2b6c21b8a3f0f2a482c3e59209350e41049d6924300ba5a6c91f93292776141c9a6924514716abe5218a0d20e60ef41e199f9124a2b6c5058a072fc610dcd5783af118e22f402e9ab1307e5be451c873f28f66a5cc3391cb21126ad4762904135665b7451c873f148651cc81c9735283613ec57b976531f1506e39f85972e6a239c9159363270e282c81c84fb20ee4e6cadf864b2022506c8545ab5a4860ff41689696b5675f8c1b395e2b5630f3c1e697032e5e28e49dd97f325f64d349215aaf94866abc91588e320e628fc47396f914716abe5219073077a67e44928adb2fc610dc85f903f24863eccc1f97f3352321ac4339473217e2c1451c873f2e6a13ecd48887f26f53ece51f87951f656136d4d984cb55b158cca2507394862834bf19073339611ccb675073afc610dc1fc5963850e4c7ac58d9893162658c83998ed28454c2e12d930aad6f290c91e82a92d6e48aabcbd63d2f2d6aae337932ea97b52f451f5aa9a00a5e72cf9cf0333e55c0e51f88f72e0628fad53c30923e946a64f097a2b1f3515c4aa98f9235145464c585e722a15e8e4c597a2b153) (q (ReplayFast.packedGroup 6 0x293c8c5911112f6247c4b6502da23e40b48938845147244443449b671fc249840419b10b6cf293c4bd891f12d9449e8938a3aa863240c3d6883f108a21c49b288e913de28f4a4097890bf61d549c6918b22223f7448f896cab3f088cacf963d235d6d6e0d8822d36b544ce2fe85fb2d9944e605a89ef045a44e40d886e5226615bca18502d908a240c2b7918b1fc640b47f086e124c206c41199b5aa31715bc8c588a2b6bf21c448197d136c628e405a87d50f5a27bc7c68f892132457c41f8a0f0fd21facdaf87ad27026d9cab28a3cb6bf6d7c05a856f11463efc830822d04396d7e48f9b5f22216d9e97f8a3b077a52eadb2c87136c628e4be895cab6c723ac2ca915e9f733ee47d688a2b6c357548e88ddeb6bf25d44b68fcd12a5485e2fe83f9242e0f7c84f5b5d8c3a51c2dadc0c10e4e088ad14da2908b96d662fe81450db96d5ea2f94f6b4fb23dc283898b34f96d5687f9afab6a70ef4251989ab6a327f424285f923dd6d3e244809704b6499407d8f0120756d364fe84852fb16d2e52185971416241caf95b49947651cc99350c584564312da3d39b2eca5e72addc2b52b756d1647b89dd130e1d0c9915b4388626d061e18400b67f60fc7d98a3aab8328e487b95c120756cf62ac989ea64328fc990936cb6774404c4f9b39b10228fa9c7c47d271d55aeab59036b1ff6124c7f55a3ab46626451d59d7b3ae2902c28c5070e7e16bad9bc925077a115422689d30f2a6cdc1e78455079a128cc288a4310d2274c49297bcb66f28ec8d4898b129e020c83a822d03b56a268889116a2af455c5205239894648e2838d07118ee4ff4aee8c51189e2a2c63c4fed864a21ea853ca3f3102429ac1dc7e130754d3e9a794fea1533dac8545735ae6a28eaa1bcaab286d5f7e0d197deb337089cccd5569a9f255a2aebd5d71fd9618e7b59862b1e71ce4c7958b1b1622902d27da4f148551167bf9444ae9721c4192974aa05b40b4d4454bf94862834acb5541836a5502b0bc9212c2d58ae490962aaa1f543c51f558d8e6e56327e9cfd3297d658ecb18a40af535ea452053b387824ecabd3c6212f4d4ae615492b8b087610c5205833873a60cac93c999324d6cd696889a2a3af475c22b524d86524932d79d23d35e543f630f90fca9db02c4a76539580fe4e52aadc32d038202dcaad544ba8961b92940c32b25013d0e12c8f42a5b70ebc96d4ff38e023fcaab8c2b52ae16476432991caa5b54b46ec5ae5b5ca6a12a9ed53d2f156cce0409660b6633b5476895f8b65f3b6c76b95f8b65b09e41bc976eb65721e4a625b29a0de4d52d93d457207a1e94b2357a38aa65e8ad52daa527256c9648f89d528c549f64fe927cb443688451f5b238e7e6c12d90d05f2edd6c664c489cf36314e164ca9384a2e30fe4a5791712f296c7e51c873f1f3141ae2f1906ab63b27644ee8a4eb1ff63fccc1547ba8f628e2d8dd23d35d16c663a69322a2cb09f48b2567ba47a59ec1fd5b17a47a6c5c91e843707f16c5e52087cb312e28facf2cfc933c953663f691110fd65d92a96cddb2a5a5362998d88126616c5613a8344b62728ec2ed95a6b62305740ad9354b61f4444b2894f8a6432b34990567d882e59f2772d2c31dca420a884c73926ee4424281855f28ad6c360409b0b86fa0d22d84c0792d0548ce06085972465661e51d8417330d6a16d42978ab60f28ec39f86172b796c1651d86172efd6c0e2f389d520116376c6e8a40b5836b045215b01a0f26bfeb8294e6b5fb0f3c95f5afb881e0ef41fd5af984aa6be2b9cd739206d493603c924cb5f302d48dc5ac1941a6b02d7bc3ab01f56bd62f389d512a96bce844881b26396bc6872984d010265cad77d4f30d2a516ad76d1d11bc16bae18f8275069549460d1822b24a16ba6bed83fab5cf0ebc9b05ae5b3224c14bc55acb879a0f3c22a95fcb307318c51e8a3b189e4c14cc15455a08a450451c9ac92f2604ac51f945535962902bbec22d08e606bcbbe59ff835e11ccaf7562b8f1658aac20d2d130813eae7d599ff28456b8e84487ad06dd6b861cb847704fa0d32d05c99b2fb143f635990fcaa2328e401f810726a5672693299c92a21671ece39a0ab5bf0ebc4818370b5bb68f41a35adb810a020c8aa5053a0a6417aac6d63d2b1a076ad6cc27905c958a63509628b53307c4d4c5ad78f5a2902d6ad7652a896b4ed1e903a9dcf3b9c8925ad1ac7a077ab32cff9224a59841a680812cc96b3ec67964d1e6e3cb4bdc5acd81065884d585a49a0ea6922d65d7f335616b2611d977cb58f16742cd93aeb58b179cbb45ac39e2244929d7d113207245049d75ac1948621a498855c180fe5702b08c8712c216ac69879ab0ab2710dc1549592a9db021ca765abf93aa50cc4e4542b81265e428bad175285566d697d96fb336a40dad5ec9d5357721c4b065ab98eb2446aae7c597018228e411d95ef2b9e40ead5bd2d1085e10dc4b085f7147942a62fb94f6a61728f421b805d2615629e244928ea8830c842429441314e606a779c48528824e5a842c4a32fd55bbeb77884f21094a061e692809e033c047798370ae4b40dc89a9724acc359841a35a85a7aa28f46328c6d3509506e6528cbf2a355d2e76b8ed1011a44941b84fbb93363eeacadc08d32b65d2a77bcef72e963c0477c83469def3bc477b8346adbb28e42b288e72211) (ReplayFast.packedGroup 6 0xeac844880b227a0c44aa591253029406680c9361204a403ca0e890b121e4a84a0b885b366a530c4a197a4b2b70eaccad954b2279462e242981ab6cb03ccbc24f8d947e105c154988eb61701fcd85578995ea4bdac90d4d13241404e2f39b48ab1338e4a009588a13f2ba499658afa4124d82885c485221561ee251987a9e1b3b6476d8a4105524394144842f2f71476624291d8afa340e483a892329ed5576157955cb3af1b947d886dcac1b41d40999158b5476a8c51f579f931e5e7a770ca3b0a0e558adaecf6924126d729c6c51527194e1642b867f27094e8e98794aeb2eb1784cba561bac36290276ec56f1156228aa7ec0d3019a4f12ae0d30f07f155ee4fd87ad12c557d651e92c314d245aac64d531319257e297ad07908c53d7e7af8f5d25ea6602ab7c23726fd59ce81c87a730c9686612c875704393bcebed92d108014ab64fe85fb255964b6bed9222a66b27f44f991d6ac0b290c2519605266a4cc451e87270e421cac2cd859d30da45fc04c856f28be64b452095712ace3bcc25181bf0382490c987979a9de75e44921979b2f8648f49878a3f2086597c783d6a92c55515681e94d30dfa06bcd115567947a45fc2b789fb0bf65464a6f903d28ae1e944b6592d93f628f42fd899b325a559ab02ca390b2e290ad2bc9fb34f54cd65218473266228f499a9a57233e166c2ce945f0b2e28e439387210e561cbcb0281af25220c84c3684a3147a6064ba089fd2ae25154d3d56058b3a166c4f895ff357d51564cd8a40b4af166c2ce945f0b2e28e4d2b9331147a1c9c395929109465df40d79075359a17ecbd68a4129ee266c3d494552f0e6062d2bca430b2e28e4822965f0b3a166c9988a3d0e4e517c8cf90a920ea5df299ad335266228f4d2b8a430b2e28e411983212c0a3b348228ec91e0e1214d599125066a3bccd0c99feac0b0c84d2b8a430b2e28e411993350182581489296732ade00dcafa942cace7290c99a9605224a0c8424296731482165c060957b2b8228e4c0d83af2bbe233425183c320f253f48eb5605ac0a0c84d2b8a430b2e28e411980c12ade00dc76e942d0212042c07880eb27460dec24284a31dc1581694890372a0a5812da0d7c120713b867708abd085a6d02770c3fd26024902da0d24107f560268219140b4af695cc0484a33681621eaf79886b0130fdc55e8485064206bcb575a5787e60fc4d2b98091486165c51c9331147a08cc2ce859b33fe2754d0c887734a5695e2428321237d67fe04199feb0134cd452185970182602499a91251486165c51c82330182695c2429ab2b4af695c770942d288243dad2bca430b2e28e491e933529fa41e4242832136125b0ac04d5c128831214190957aa9fb1cbc9489505206e410caff94fd28814cd60609335147208ccc04960b14854cd62cb8a42a42f41e48ea535980ea021c9ac520f93166b12980c3ad26013e1657a936a9f7310a421a8a4ca663290c25185972f7628e2db1ce4f3686676a773cee706915cbe51f88e32e5d3e1e27b851720ed407643889030faa40749a3891f1f0e28345079b63147e1f543d68903207e4cc47c48fb90faa6d8c51f901d1f0e28245028a0d141e4cc47c28f89241e3fe4481903f0552205418492170c3228ecbe193351e4a695a90bc7ad147a527c12a805d242e420a7dcd38125a2266c95f8a3d2aca02f4921520f8f5a240c4f78871107e445c968899b05524afc51e983f04aa017451d9083223e55942fe83df016a5c6c8f78a3912ea25c491894a111c2483c3a3937122023ee481e53319ff24074db18a3f0faa1eb448193311f0e28345079b63147e583455599d708025f44156901d207e095405a80bd2e0a28e47868f0b2eda62bc1158a3aa66328f428d899b20ee4e04c4082a92662105c51d84fb147208b404192d4b15f1f5427d9693315e41dacebd7d136c628fc7c3960d055a0aa45068a0f140a28243ea87ad120640fc968949f0862675c9b4921f1f02446484f901312e2470c2fe8255016a45ac51c9a5714761d1c90795beafa33e1c5068a0f2ac958367c38a0d141e4074db18a3f0faa1eb4481960d36c628fc7c38a0f140a282481f921f0a363e0412a97d1016a28e44709789017a490abc4d7eb2996570cd748a3b2232427c4b894a10bfa1d1cbc4916aac1b41dca4f983f147613ec51c80b52ac95e269079260afa3283450795649f0f40747b58f692c4d4cc651f9381107e41dc1849330a03b128c80e88c310e23e1c0d897d1147a5e24811960c9f0f03042ca859d1f0e3e3451c94e729020964116821eaf134074461978936c940763ea9147141228145079b658b3a165451c8f8d1f0e03043ea87ad120627bc4389b65107e5f4451e94810bf61d5412c938d2aaa407451d918b2a8a402c48f896cafa316740609564b6cb266cab28a3cb6c721c4db19b652fa228e44cd8a3d09466be2db2c87112066d94be89b63147202d43ea87ad13de40fc7b48f6b36be3e0cdaf887136c628e4be88a0f016a50c405a9564a86328f428d948104b246e27c1d62726ca3e1c7c18ff911d2237c41f938110921faca188255293e017483191332272416488d928921ee6d6cacf80b507563d0aacfc8a30dc20eac1438fbf05fe444415995052b3d44e612a805d226628e489c8a390f5a02d412a805d120627bc4389a9d205a21143d689ef0eaa)))) (q (q (ReplayFast.packedGroup 6 0x4cda7e6d7ef36a2449c10b8fcd28154cded7495a136454056ad697ef36a2085c51e8431257e64fc51f5aa59476141c996593f9486240c8e655adb6a2085c109930a9f9b25d47bd8f7713de247cad791191f9a3bccad6547f94861cfc38c8a3b362e4ce2a05db510426085c24491d6a617121c8eb572388f25c8aa35c13f28d54dd61399374afdf2904da88217248e28fc5209b51042e0304bf7930b360a0fe4217940aa6175fbc5209b51042e084c8eb848728160acc9858a4136a2085c911821323ae11fc24197ef13fa121c4ba8a4311d6502c060923d25961cb438c98c7132a591c844947f0f560accbed820b017a5c1482190392d5264fc2399aa4a48f488cbed92bf082e10dc923530ba6165c12863c5ed218d51febed9b23082a102c5208aad247a412c7bf8f7b1eee083c06084fd28fe4bdc90f80b526ee535c80a9337074e0ba4920885b209e217c2e087610b8d4cde52093373186552aa05c3f9295e4b44c55d8c714795fbe10b9b51123e084c24491d6a15f4b44bec5b05948623ac506887125c56a96521930f25c66a9438c9b0526156a960959aa4b27f5afc5215247947a6c8ed918a3ab4df062c3448a3aa763515cc1e4f07a072482478358a58bfa4b727dac79120796d4605f80bd24856d6e7859082b2bf3b6c76b8a3b026250f4caf502d88824c628bdc08308e66c52991c9cf26453c465208d7b2faa4fb296ed21f25a2196c84158ad92ae2b7c4a952cba6c22c1c9b14f058bce1902c57ca4311d662bab95c4372bc13b8ebed94a928c628fa7a9cd9d1ea53c9e7938ee3206d6d9e0429660ac1b4494b305127a24e0efc1e09704a24f085c1098a43224e2834bb55127a24e28fcb069b67016a28e410b821333c26b04b068213042e449c51f80bd04165cac10982172c1a678405e9127147e43fc10b9127147e02d451c8f0501825cc49658a3c9e0b58348938a3f1556084c782572bae5628ec20f827d315a4b7402082c11e2244948bd5b67855229028bdc46f06420d32772ca3d224a3b94028843528b245aa782c91f1e0a04bc9af4f058bfa3c144f89b5f23dd449eb06923d224e45ec109821733c21aac5218213042e6d9ccf0887710f20c94893902d1482583491e80c104166d6c5219b5111d602d451c5b5b88f602d451c9b5b2be66c4447f8fb5026662949d88efb010a6b6cd378ee926263c5c81d850b13e244dc38a948b06760f4c923993f123e25ac411947f23e245027daca3908f6084c060820b1476455439f968b28e6141cd6d8fb5215e1cc4bf798ab0ad23f9483a970528164e247918f9f3126621a8bdd61d2f616d465218213042e6d9ccf0887710f20c94893902d1482583491e80c126c2241c47f80b514721ce423d9b5109fa63849bb80850d8a1b048bd80c1205a290489380b5148628e439c9b5131c20214b06923d0426085cdb39b69042e40b452080c104265834c2c912733c202d4dad923d26c20ebc5218325041e4184d2a8a392f4e48d451e5a55a282410cb828f2334aa567adb4c47b36b66c449b0820b0266079451c873909fa5d9423d99e110ee21e44e289bd36d228e4b28827d2516611ca6c880723696da6db48f192dce63aa8bdca3b369251cca53911d28e226147f2880f22f64884db582c322c96dae9b5965136d20d1c4be837f25816d4623d8217205a2904109960d33c202d451c8a4310ee21e419291412226410cb828f2336d2118c4bb9b50b6d369547f0506187d20f6c1eb981b07aa0f64c0e962f1dc9627e2af989eb6234b4420056e79472411c7cc9125010a5b9a7f0ca3b28e6262c2f395a6b6b71044dad589180a26242db3d1272c1a48f410b82130182565cbb551279486085c1098a0d2ed540b6b0682170426030410580b5017a40b2c2cd60d042e084c060820b016a02f451c902d30b22902816c2a9261e290c51c92232976263451d9aa922aa021409797eeb0b3290c475890322be4734c2c559f947228ecdad9235147a5dac5218a0d2e616d6e51c8a4311d628ec39f85072eca48f4162898d25ee4444bb591af141a186c30e91412c3d416604298e0a27311bc8855431adc654c4ca895f8ac47103c21b8404b62728ec30d9b12ac1b583405a8a38ac1b583410b97292aa66ba406080b5355328fc52188eb1476141c39b968b22aa5d942ac9aa90f9e3fdc80294c70e5a48fad54ca3f11d628ec2838737369251cc2f085db24c24824d54560d9486085cb948a3f2aa628ecd7482130182082c23d9adb03b6583405a8a38ac1b41d4521955314761cfc28388eb2c1a4c9c30d861d22825daab06d55320ea58349938a3d0e5a52bcb114f838a0e4c9aa49c6fd29255ad602096b4b6bf11bc13e897707a56be696883f8af4b0aa4bdf8a3d086e0fe2a0bca3b0e6e558a950d88b12064e02ac3d0392b0e5e9ad4dda9b25426a6c0fc8fb8a5433ee40fd903ab05f60bc8a0541d894652bc51e85fb283a112c227900ea83b290c4389281075621a4192964f302a3bdcabf954b25a22054b4d502589464094a57564f90e20eac4348325243e014c02c982f224a45041a39043206e024c03a964f06e5403e19284a308e6118a812caad148621c4192805d04aa605481285fd0bf6420a812c9c71382290c02e82b510e2594494088eb10ee21e44e289bd064a128cabf8965102a41e4cad82e7203203042cb94e6b02b) (ReplayFast.packedGroup 6 0x10dc05e8f272b813e1e83b9043016a28e488c91cd147e3e1c05e90fe9f0f085c83b99f91476446405a8a39239a28fc20b83fb017e02f49215077816a28e488c8a3d327e42240608a43141a41dc88c80b51472473451f993f15f6290cd5c8f87281e28344f8891f147a085c109820f0182082c05f80bd139e272c23a8a4313720c849219827267248dcb129b1708c65abc1a69b2d247a206440188e123ee28ec240847d06ee48441cb8413045e4dfa908c3f931d63ee4a2c90470a0248449b8811735364cea83bd0772612619c51f5077948628348448879315e619c51f4f87a232290c50680b514721aac4f8891f147a64fc84482170426083c060820b13923fd41928879228262bc51f80bd30ce2becc4593611ff240fc5219243281e27c448f92bf0862549ca398a392ede13ec39f8f8731d641dc90f93f708e60214231910106b25b241a980fab1935f9cc645337a486693280ac32108e65982afaca43141a4c2443c9473131628f439f987d315e460c2ee94671f0657d4d5a4f53947e358c8e98f52aa4f28ec95f95ed082e4b5a88cc321017e02f49219420adbf4a2ca2f54b791ce559e2b285aeabe3290c95c9b172be228fac6fca0736896306166976e9ea7389c5208d7925b2361c9f68f52b0970aa4c255677886e0aa4c1f593fb27e02fc05e9242ac4f439417f5657855260fa793ca3d14820eac02e931d36b63c9ab7bca4310d25bdab9bc92525a20f744b557b1924a17f41ef8964ae5b515ccd957efa24a09e4cbd547f87522932b57c4852d5d64fe1098217327e51fc52097ef147a266c1909392b27f51fc52097ef147a03044cd993f2e5a5ec2c9fca3f327e0ab491e8a4324322834bee9737253564fe10b83fb28fe5fbc05a8a392e5a28fc20b993f14755cb68e68a40b27f02d451c8a3d0182290c5069730a8ff290ca3f8a3f327e283410b972d07f2247c06096570fa24c248a089f1356d595e51f9657141a03049b0565791d602d451c572d818248f45218a0d26c223ac05a8a38b27f085cb83539388ae17ecda6547f842e5fbc10992bf25a210bc51e85fb2fb227f44f891d6afdf085cbf7947f147e10dc95f5813890a475aa3fc21714866184b838a43018228349b088eb016a28e287ad0f5156a475ad82c28d28995fbebf780b514715fbe5218a41042e084c06097ef239a283451f92bf25a210c44f89ab9123e5f64cd985f912e26c14a3f919b2c724ce4b1288ef11c2250449e9b1723ee28ecc0998eaafdf11ccb6758138a02604ad82c43125a227c4bec85f9123e66cc5219ab9141a1aac8a09b050faa1d44a509360b60b290c506914110f221dc3ea949f26c267944709b04a1331ce451f88eb0c2e179c2839155356a5d942ac95450f226a0a7ffc7a520023ffc8475b05b3e21cc2ad6c041030e4d0278bcf151e2e4cfac4fc739313d6d464388875297163de51c87152f4a52acc7b8a3ea997532c109821736a256b4d828a412132532aad6c48523ad4cd652188eb22bd6c1605a8213042e6d44a6580c1147210bc95f83f9147e6c1424291d69f073e0c51d54cba996084c10b9b51123e475c55a94b8b1b74b4421b8963147a1e94a3e98daa997532c109821736a24cd4ad6820f01825fbc52180b514724e4c4818a41244645c45558a3f11d664fcb68896511321b72b68c5fb2da244ca9c9c0b51486085cda8820f0182082c9c992d114724afc1fc8a3f247a23ac965972d141a21d4a5c53938426085cda893352fde083c4b4896b0bf61eb451e8a4100ba44cabf7c9732996084c10b9b51266a56b4bf7820f0182082c05a80bf1472290c9c980b5147225cca65821736a256b4bf796571f761d5c8bf8a410ade40f4be19b06acaf56b4109821736a2290c0608a3d257e4b4421b8a41120668442fc832129722834438940f2cae589cb3b84752d4e118c042835b24394e4e51f88eb272628e45218a3f11d625cc7dd875722fe17ecc608a410ade64b481e850331be67d48bf8a430f5622644ad889328fa5cb4d8b9566b1bf5f64bcd923d25964bdc38c94aaa72728f4c3092cb0e461c645038a0b272648c42fe937733ae637a9c9ca390e3228345038a0b24625a2c51d9393296d542e7cb9368abeb17f40c595f4a997085cda89a4ca1336d4410b80c11486283484c923d34be532c51d8a3d2e625ec2923c91f33616ba67be8f7928c65f6c91151bda07a534c2b786e8b18328e451d9b070e7e141cc6055adb6a2085c10986ab08e65b3abf7c21736a25fbc5208a4312060304ad6821736a2290c5068321297156b605a8a392be656b451f91bd257e6ba492355ad864252e2923d2d12fd66c8c51e84310be66842bf7d7ef36a2085c10980c1041602d405f92469f9b01747e65247948628e49238a3f11d656b4c9f8fd324465f6c52193352a1615c4b6f92cb0e5a1c6450693350be6524c810944b22323f5ca9356dfa47a48241fc92d1085e458ac9fca430e461d5c9658a3d247a52baad6ca430e52482c9655119a96e11cc09581e09f9b28f40a0843f21055fbebf780b514715fbeda8821704265fbc7e6847522325fbcad6993f2b5a0304b6f901536a2085c99b593fb27e28fa88cc975223211d4c9f940aa23328fc95f92d12d9e2c3488c540bb6a2085c109832108b15b7eb6f91bc9f9b5fbcda8821701823f34ad69015148664fc5068a3f237a)) (q (ReplayFast.packedGroup 6 0x17ec4f892190eae675c05a9171251661544f8820b042e083c90c9127123e290c506911930b269549678a3f0eae630c5218a0d0e7258a44629742b18711ccdb492232fb60304b988a3b016a17ecceb929911d6481c10988c53186600c43c8a3f11d6140ca6192f729ee3e84bbc9a48b007515c4dc9802a2e3685c97194af2f3645c4b4f9529127e63dac01d8031fae3ed44ab5855b6d2085cd2652cfb6d2085c521928b141a6954c2c80c12f865cc451d528bb6d2085cb835a5594866da4d2a82172e0e28f4a57923d30b20aa451f88eb141a48140609207056610dc109820b041e4a2c38a80b500ba670482192cf207211ccc2a98e0a517083c1058213147a6da410b9707295e48f4c2c82a9147e2834b0e80c111d6481490382b324465f6c51f88eb147a10dc02e99c12512410c81c928b09fa1e4497b8a4310e20eac1929025090a0a44c15981b32f2552c02991ed227a4c3c40b9043305d409652188712ca24a0447583ab10d221dc43c89c5137a27044e38325204a28f42fd941d08961224b2798151dee591cabf954b102a406489e80c1050e0d9407c903b04b2411cceb9a5aa83b5944940941d056a41e48075b33a24a6ccc81d5a55842e084cdb49a55147a10dc95f9b69246a6da410b8213224e616451f992d20c259449698a3d30c223ac39c820b0182247c50680b5298e6c942af99c131c26024b1c523586425082d2ac47513aa5b3a830d859224e4a2cbd085df20c2247c50691412c714186db482172e0d616605a8a38b1ff63fc9e45b69879a0f3cb82589393fa69ea9c4c3212782520c658598188826602af4c8e7368d56b6ad68a3aa8170aa4c21595b8e6a1d0c5275587aeca515aba4d7492b0e084c10b9813141a290aac3c42f2b0e0f1410b95871d9e3b34ae04fcd9d9e3b241e490eeab0f083cac38a3d1f9a5c12ac3d7492b0e02d451c82170182656ca0582a9148628fcc9688eb2c3a481c90295e92e09630e52197a50e4a1c54ba18a3ea81710bc1fc595b885e5d2410b923d07f1561e1e18213042e604aaf4d47d064a532c05a8a39055228fc475923d0522084c82195e92282561cc3784fd243e656c97b533b8f56619285ccbe5147255dc85c57dd94821eb44cd97dca7d7247cb14580d846a1264210980ca88f0ca4a23561987965862d84c321206e41e4d8453e7a7ce4facc518d86b0471214c11574391d6165c5069207240a5d0a7c7c9fb1f1e46f2d4dc09929a6516a9b8c05d086e4c72908c2731f49651e81b90ed328d609e21b95c09e4f61249e64f87882e6d0aa22c7390aca2784a225b5b81b2418a792d26f2bf1549e51f88eb0f9654fab03d607147d54fe51f953f2a1a581ab12c597120657cab03d111327a553ad25d0bf34953e9676d8ed520e54be63c8897331595e26bc492e6a92b062c334550faa1e211c2819788abeb5aa499a5251838607149895109a4624422937cf291e660dd2ccbd6e3238e665c949546d98da6642bebd0bf2fad4eee51c88e70b224eeace9c9250786591aa47c757291d5fbe76d8ed52fdd42d6526897722756bb66e48db51b7a374cd7693fb20fe42d4b3a940133a5642ec858a38afa3091c1298a4ca43306c43558220b1730e64c5c5a5fa5a260facdcc1a10ce628ea83bc7210e464ce2c79c485077646aa9e7c8e7279d4ede65e8cd2aecf12141909396b0fb471ccac57b38bde5ecacceca411af24b64cce4f8d83764c2ab7bca432d132834b44593fa47a47faba4c0bf017a5d2288cd119079a0f3cb825119842e5c1c88c80b5147162e64e998b8a23302f405f80c11486283488c993f2112532c109820b0d561d5cb988a3b2dee29041d5891f2c5e27c4c0e844b1f1a247c5218a0d0d56532cc9f908901825bdc52083ab223258bcc0e844b2e6228ec109987d11d64c24bb39141240e21e41b990430c3e42a49db970534920cdc9404f8d947e3e341908373224a63ccc5d87312c523fd483b56f79486283488c80c12e6228ec8e68a3f082e1d5c35580bd017e02d4b7b993f042e084c105891f13e217ec4cd87a93372412cc7d974934be579c23992192e0a5f44a3e946d24dd66e63d487a333721ea43d1899b0bf6290c50697311476473451f84170eae1aacb7b90770e621ce492884732fa219a4860818b2bea498cb65903d310241d48fb90fd31165252cdcc99b0bf627c48e68a3f14862834b988a3b0eae1aac8a299d7207a1464afa90c133724be438a947d1f363e9488057d18f52290c506851b1032486499c93612fa20c947749664a0ef51f490c923d24864212afac519133617ec3ab8a432cee57d49219b16abeb486488b947d1f4619a288cd119017e02f49215119a23257d45068a42abeb02d451c993f2bea290457d9077223227c448f8a3d042e084c06091cd147e09d495f84312e0a410cb03962513720304afa8a41148641dc88c80b51472473451f8275224e64fc57d891f147a085c95f84312e0a410c10989f12c0e622c9b09651275e02f4d5c86ab0416549c39f963b0c3a52843a88730ac0f473451f9ac114861aac43c91f7246e2724c75832108ea411cb039664abe367e451d55f5abea446451e843720ee594448f8217041e0304af88f252e0a0174dad55f5816a28e2af8ca43141a28f421b95f124464afc51d97db147e4a0cafa5077a0ee410c51e993f2112085c1078f871482) (q (ReplayFast.packedGroup 6 0x4f12cf1d9e3064a0e640418097365a1224d4c924b03e64e52b08cbe52c2261b48648cab33065dca9c8ccab2ee7329cbb95387ac1649c4b08d0d330da600c62795dcb61732c497893b6a8bb041403f80e6b2af434c51e8c63300631b451d995730da32c465e58638d2a3dbc30d85db30c54b6e5068f418e6e1a549d2948eb5a74ff4b05d3d919564f82a8dccab197a546ad82c31f360944a605a927104a244a2b6ad071193a4f6465493e0a4e332c49ec93df27c24bc464e8ca8a13f427c51d593590d2290a780c08d1e0203eaaecc99b34f5663623e998ca7874f0caec5a75b4ea28fa86eca4311d6165c965537d94720e7c9be5633882e0ff2b8aca3d13365c52aa0cecb2a814876520915d149e264c9b455cfb53a28f284ad5bf1f2243ea8f4c5f723d14dc69b88a40afa728f44cd97d3212a40f2abcc08308e65882816c25d076240b2b10c1b32c41473e2fc86dcafc343dc06797e0a7536b2411d8131207643dc9d452dfadc6471c96f9292a74b4e9451c859714856dfe8888f852c0d4d4611c9342a74b1aac521859b0b3a444c9d2965f0bf2434c51e94f720ea4d44bbe53a5a74a6dfc0608a4301065fcc239859b0b3a444c2cb91cf147e0c8435589f11ee6411443b87cf2f7a55e4ae78a41243a27c48e78a3f1486166c2ce91132b9e29043e788772fe611cc1908ff9245658cc02e843721ba03044f89b7f239e28fc521859b0b3a444c9d295cf148258cc21b805d326a0e741c988772f7a020c2398a0d06421aac229847d090249c4b6a8a4100ba0304cc280832c5e4a64b8086c32c160354c439a23347a6272b6ad6d52c160354d5f9ad2adab290421b805d330a5b54b07809906ca096436e913d0bfa3d049a550dda1ba672c96d945ca1bb128c23183cf261e4b6c86e521da43a1e2cd8583792c224e1c84498a72722290402e8437227a4c7498799cb36e240ec87b8eeb2b294e4651e962f0eae17ec94c91452c5a675c361845326e66b342bc8a3b282a185caa290fb2722487c855930f0202411c87b989d025248a2d69d8872bde6b4ab19ca3f14861f3c43b8ff92456444cae78a412af25ef482297f308e61aac51e87570bf658cc244845325324514ceb86c3113e4dccd6685791476505430b954521f642ac7cb878b29f158ce5208a4310ee1f3c190962b2c664372ae7d6e714854e9686993a4b6f7015c84153a59486473c51f83ab14821f2c1d7808308e6166c2ce911306421aac4f88a3d0eae17ec4cd93a5091206a4c049b7b2c2a25843d496552cbe0de41be99f92b9e28ea9d2ca41147a266c94c99d728ca54547ef947d0f5225b2dbdc9f136f628f29a8ca3d13e26dea8bdc24d04ba55228e7db7f239e50d41cc8a4306425fcc041917b1e0640dc9a8901536e244928e7d1cf14820aa40608a3d2c5e4e94bd292d129b15e968e78a410946030451e962f274a5e9415483ab0bf61d5c521859b0b3a444c35589f121266e14ceb53a588aa0f3c1e693a5326240da8e7ca3d0bf6290c2cd859d222627c44cd91cf078625843d4965f33f26e1a8e7ca3d0bf61d5c521859b0b3a444c35589f1239e166c2ce91130c3e57fcd6397bd2ca262e28e7db8533ae28f44cd87570d56473ca8a94df311240f2dc3d23314756e162519a4ca12728f42fd952921264302dc1c59714854c6621a83ad26316e0621a9318b6ff503c5215093a43e424adbeca3d133650e2dbdc59b0b3a444c506919f2bfe58a2cc2c05d33096de6520915d24424da2ca3d571328d5bd605a82512de96dde87494b8b6eb48f49a35b73886260fadb8c129026e0f3c9af5073864241cadb7cdc920fd525e51d8279082e525ab33c7272ccd6db64ea891f364a40f457a971eaa17542c9c05165924a4afadb5ca390a0e5d92b6bd52f14796996d3296d733115a8e25196a2adcf1f2c43b96169e3328f4b79934aa36b03042cb8218a39f266c8a295b113e217eca6f8fb12a2a473c4b65921a072176cc9054d989460fe2acfc5fb3415602623992d389460f0c231542589464c5ac6cd98931b2628ca125061810657ba91adb312fce6562807d0251e05651e1d59946b4b73ecc51e5019947608ac9315815a06e00ecb92509fa13e4cba9c1c79106fe4e0ab27c78b207151965209111222e266c28c9464a83b4ff4c2493d4b05f0aa4b1151ed8786128ca9b554b9472157c8aa581b80ba46529b7ca390b2e58faa9bc1af2d5d55b6ab69252a8d3177ca345035afa62b84b8a5b4994763db47b4898b09fe6d22815d63d0e6e087a924c0bd249140c686c84a72311430e5fb8bf52dc65b2486151318bea44c2a6ad7db082e28ec3a494d4a06740cc818902b206a54dc9b756af86425abab66ca3d00ba5b32c15c2a9240564be6bd8a4127ce4fb4c9791d2ab6f0684adb5589acea562285dd0bb050549d62139274a04b0e648bd4fb5820e4ea601e80e6aa0b54149d457cb820a5f2a7d0ca41051a3e82c7bd2fb01cd5de61b9939d013227f436e4fa185664c72c01ca3d18c64c14a3658c3a83666528b8d51b197a4c5c65852619472165cc855ad5b5aa498290cc87508e65d22c2ac4a5246d69564fa94a0ae931174560845aa51759dc5609592b34f092ccd35b6991d64812967c3af2cb93c5e51d81311e2e0782c2cd85914864b3c51f88eb36d2085c91197db25162834ba4891f34aa082c10780c130aa) (ReplayFast.packedGroup 6 0x10c412a9301037e0704d59599f80ba4892b66ca3d04aa5b32d31ca4324124372d16c8a9345a698abe5c321090a3c0cc0450139476262c809528daba21cfc946516d8e461ca436e53cd890a478ad04d8590449546e874951ab52f6a5c51d58a1b32a64ba92eca41261e497481b4f8d89463e32a8dc48703526022bc5c7491dc149c627f9562ad77247c49284a3090a06bc8eb579f8bce5e7adbdcf2732dd4b0e85f9310a02713fc809509b80ba426a9b6db43257e5f6c51f927b0f2a238c9b65ab3b5665164961911f027a01448925ab3947a6acc9ce903707c66dea85cc90310e6228ab42ca43120621cc99c50c18dfa4d6a9dfccb132dd6b963ab86dcb38f105c1fd582592ea1a14c125a45947e141c47592f6b4f310c4d3c53919972677acc1cf03309d4326864999131aa5eacd125387a63a31b4c6a980318a26892d40ca3b189e4c14d4056d7a1ae65c462893052dae313ac61d3db3185636e21798daae875d0c52153bda63a4ef2c6bcd9f31ad680e6cf9a02b1a7367cc6953e79b3a680abb0d76127cd582ebb08d88a3a7474c9f35535a3a63622870ccd121c16536668994ca0e341c4654534fa0e232aa9ecd07127b14ff69fe8ca8aef34ff465550dba7fa4f62ad1d5a321b54f26ad193c8a1af568c6535849b092435a9ead84927a9432686490d6a133426451c5873b0e65de2d54daa914713d7ec458a42b24364a4c9057d7afae290ab11c2a92c453d667ac8f5ea8731aa43539438ace7622cb3955d7abae4d3a854cf7321515cd6b9a8a38ae672834b9951318c2a44c281ad035147959beb378a3cb037606c51e53cfa79e290abc4d789147d6da6db48a42b13f627c51c5139864244e2980c257260159b64ef966cb6bb3dacdae52ad89124ab2c58d8b12a6957de05f82af1dbd40ce2dc9032aadb55b451c580d872e6032bf7c2872fdd431e49190c6a8d70694a3552cba596290ab0bc7c92c2d5e9e3e697a6a25302d489490d32bee1c645f28c4f2bba4ff451d98032c164e1c6b290c933064e446539a45338e6b945e893beb5cb3b8451e5129a1a657dc394872d0e465f8c8949ae5218257dc20b90d3147a08cc021872d0e460abc15482ad148217ec84b86732fe65a1481b5ae5ab424214c1f892525a26b940dd84731f8d6b96d3d89fd30314306afb82332c6e434c39687232fc64e1c6b281af03a64304bf99436a1834214c1f92d12182487cb529a1eabef434cafb8bd130924f549fe8c6318da6b94b0590b92722329cd2296bb338e61b49dfcc63147a28ec627930517ca55dc9df55f7abee28ec52185970e721a54a4790d3147957de521859709461ce4afb8695291e28f40d79a26abef3144aee93fd008608cc20b95f72c6e128c5f280b530da432465892712f16546c9f181af3142689cd0481d318c64f348b6839936625f2ca4b9870b077185caa28f04ac571f3c437962aab371f2cacd5129a25260ec51e94352522490a894d3871aca44a4ccf8a3b1316421c3f0891f3589421eccf983b18ca41c49c3908730926a14b058d653166290c506859711d66da49038fe0b1672f44c59939127c6128cc50599fa70e60ec51e908714862834c248d652b262904ccf898b3076290c9c38a3d210e54e49c38d6511d65e4aa9ccd652b2629048949538b33f60ec6329071350a582cccf9753272262d4d22553981060e642f387371486447450687cb00861a844ea8a3d016a08cc998953925aa5fec9039b4b36d223fca3994a71e0a3f8c48f91c32f1d404e51d87372025421ec1d908730926a12843d83b147a336c63290712c1632ac84399953616068cad55129b07644a49d29689307628f421b8a43141a4e1c6b28a410f96565cada58b398ca28f45f2957731655a262078a43307631948388a3d270e35941ff92bf247a0abc15682c3058e129cc249a852c165a24632907130926a146558a3d3616093ca8493b3045a4c0c922822300ee4d54cf1961ead134f8cd22999519b65a04b44820d042208542538a3d058e0b0c15682af247a4c0ccf180772c3e4d52b44d8b517ca55dcc598bd10b2e5a24ada512999b631948388be5225243248439a85332a32acae59b0ab1874f84c6155fbabf63bb4a4b99c4b07760ec9c38d6509464b6ca0e9899016a0954a81821d189e58f4a9e8ee130bd6266c01984927a95076a0e8cdb2c1632ac84399952b4a6c2a96dd83b25b6290ac61d8c3210d60eec1d978b17ca4322c1dd83b19b63144aee93fd2c1632ac84399952b966c2ac1dca4330762904c4c93871aca5bd4a88583b941a5d4cc4cca4317ca275451d875718a257749fe927119621a84abb93871aca4324bc5951b27c64384c5a989917a21ce448f983b2e8554465208a3b046602d44ea87571476105c02195f721ca58dc83a82a90d420e64172965104fa525ca8887e5123e253aa88c1072a224954ba15753a70e3594ba987cb14855d4e51d9605270e3594acb8a3b0466105c02195f724c64e1c6b2975304a202d404b8a43273e5fdaba9d79314755fde04b839904a202d447597f735ce5d4cb6080d1302d4e1e9c3977327ca128c8b898492f1545c662895dd27fa32ac8b85773a70e3144aee93fd2c165e2c5f290c8a70f4e1c9fe984927a94e1e9c393e52ee64e1c9f290d32c215dce65897732a354c7686493d4aee7434cc0193d517ca43229cac39904f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac51f988f32ba3bdc81d4ef1941a4d849b188232afd581e3919606b62b12141e18460a2033e44880560788e6165cb038a3f362a3bc4a2188eb06920d34b28843714821f2c0e781d32ad2203caf95b1588e6196412c921f22d617f48f98ef125a26c54b038a3f0a0e23ac7c89b391f02465421a8a410f9659b43a887592ee64f14d8a9b392c0e28fc283841127314f169e289d513b645749a197db27314d0e9909651126624fc1a291ef13fa071cba453c58e724f1404286c720ea073c9a153c58e724f141a4965106f60ddcb8f93990d8e490483a9350ae3f157c2ac945f2e3e5722cf1d9691c9e42ca778c4731de16026d6f95f29de3165cb038a3f0cb2096490f911f2886573c4758349069a5944778943d1e621f2c0e781c703a655a44098809101e6d3446e98092afe5d22798da3d1e620ebccf14ef184b2487c7788ef935ee03ec52087cb35cd581e239960731d209e40c3818336655846046810f074a03ea8b8d4a315820ffac74d60728865dbab5ad1ef12ca4224c33553b84fa11bc1a65607ac0e63bca1056078cb2096490f916b0bfa105cd8a9b391f02581c3149398ac0f2754b035933b266429ab03d71d2282685a9fbc7592ddd6c56d8a93f72c0e11cca9d5b1588e66c52b03c65904b2487c8ca916b23e6447c52085fd25a268429fbd3f72c0e11cca9d53f788e66c52c8cc8eb0b2e096490f91370b5e043405a9062b62b1ce451f96c111d6165c32c8259243e0d241a294432ca2465452087cb26d6203caf9553ba886165c12c8739243e0d241a6953b010a09e4880943d02223bc4975911920c5581eb0385970e726c540eb8085301a196412c921f223e10a421a92d123e645ac2fe91951482646404284a3301a105c19b905f0452511c04181d327ee57b49bd96b5026e5992d8ac4730692603432c8259243e447c214843520be08a42519607362a06bc85881fd31d1646612c921f0d965f643d188232caa534c88c847d1f2664648805ac3ab5a6b0abb9c6cb29a61e8cbec571d92465c72c0bc1a923455b0612c921f010a44dc06280d120c54fde20b93f7288e074c0e796c12485581e38f9606ad8300ec0b85607ac0e0f3c1e68ac1216163be1e783cd158242c2a45c27d08de0d12b03c659243e581ca1084a3362e0964a4591952572510c51f976f11d65944c969324a917128cd8b85971482522c39c95e528a5522e51f88eb29165fdc39c9b7f2f765d92bfbcf771ef6564e7bf9b6cb6ff6dfc51f5453a8a66cb4caf84733665581e32c8259243e581c21b91952886057cbb796512b2628fc47592272969581e52096071efe3dec7bb942109466c5c2cb86590e72487cbfb8a3f11d6522cdb65607948250842519b170e725fdc51f88eb1316179c4ea92792c0d522e12c92d5224e11bca4589f135ce3d0cb0086e1287a63babfbc4a30cb2096490f95e5362206bc8629b2d08e644642319b0d123e208ca1e98ef2f0d4e7e7948f332c2d4d967fc9364acfb59f451f559b90e2566a946cf6b1eda4a32c5acc63147a4e1caed98b4a4ab64d44e4596187866582c6bc10d296d5646cb5959131ad46868d09828ab1337449f98de127f25c9cac455df9206577ac42ca3b13165dfcaa29885207954469778dc91b995bd652087a92a154a76041929cac9b0d34b26834714720214aaf873926f556de63b8c7927de56dcafc585fadc657e2d9ec739367954f623e8467272d54aed858c9d2835476ec2c91daaa6b35b4a9a55678e72559accfd21f333d42a67b78f6b28be42a2a81ca3b2a8a40f4282909e9fe34d8c851923d24062902b11c3bd2c45585e1b68ab506e5583e12a960ea4730c8491c5023894a4ce29bcd3791f5e5b12963ca392d92157c9bc514d947e6dac8a6559b91d6566ad29cd6f254d5076ceb95ae9dc73b8cd8853af94823db47b88f7314864ebcb2887d32282128c8f6941d274a2834d5c9a53258e428c23a90231ff2221c190834d06f60ddcb0b893f139628fc7f8944725a2264cd7e92bf149e43fc228904f29464c0492b541d9482290ca2791ed13e229045218f6d1ee23dcc9d79141283a24b43d490452c2e28fca8192d1085210d4cd98961127e17f40d784a32eda54ac1178227079e4d7c82f9898aa575c14ab290b12f7a28eccfc92912a564502a81ca431ee63db48a08a412c2e28fc251941d208a5594d7e9704b133072c80a541da83a128c0d783c32d5d507651e8a410f5224b44cd918793e2461a96dc9f12b3d671623792f4ab973fe49a359e3a47a4d82b6cd3c932de5b8ccc55949817a06b4ca4526b9476105ca2959a3a4824e62c9ccdc932715ed6bda99a3147e4bcc52057d5afaa49acb6c5303a1be628cc695803b092600c62853b3a60a5426d12996ea70f318c9c355b5b2d6635cc51d8a31b05427602c909cab2f08ac1125689850e44f2aa1d2092a8640e2ad5d63d0e6e086a7f1c2b524054b560dd96a2b16b65c4ac090d6aea7179c4ef89892f4165d6a2b903d0d1265d2bd5c6e3353a6a2ac6aca3b13163e0ac03c61f300d3ede0d4984eb673142cd9c4fad9f5a3edcd455849b0926644c6a97ab1e4d54e6cb799eab16711d44ea845cb50b6764c14994d358b46849df5087947a017412a9288ac6f6644ac590c8a80b53aca024f13b2de562c9e4560984b65822cc3d9871e2658da8f1c485035e478ad59c321090a) (ReplayFast.packedGroup 6 0x4bacd3e9b45077a128cb7b91f2b68b27843ca9b450bbe6514363904d2aea4fdca1e97db25ce4e62c4dc73909fa6462b7bc5972dee626ad3ec7390a0e6462b03c4170e7247cc2b2960711ce165c836928b148255fcd3e8f2f09463e1a797d1f3288a1d643a8873913c215949cc906d368a239c2cb9ae72ace487ccbf936125d6208c47f882b287a470c82699b3328a40f4a2f907b1e5d41b6190906ca4c30c949a3506da0da165c8f988e72ace159432c82590e72487cdad92611f0242b429392b5214e64cc7d98a41103a09642519119218964ce39c91f30aca487c12c906d36b649847c0859711ce559c32c90ad0a4e4ad485386313266519c90f8259147e19648f9859711ce559c39c906d36b615949308f81215a149c95a90a726de5f8c5069afb055a0abccc15467a9122784363536f8b2e67e4b4359339f0218ccc9958d791ce165c39c98d726dd41b6391906caacf3e4c7c89566a0db41b491e8a3f082e1ce48f985652c0e165c12c921f28ce28fc20b873923e61594836923d36e63e2c4738597075e0eac91b8a4110d642fc40f980513c2517c2ef93ab0d8d519ea3381832dba4b92a33cf8b23e6196412c921f232a2904a339310adbb0234b2e96dd01f5519e85f886b082e1ce42b2960704b2487c8b585fd28be519c9cc580588626012836d1f311ce165cd738a3f0e721594b03921f20da5dcc975943d030a062447392cb147e510c13c934906263cac9ce980d271d5dce8f9859720da5bdc51f865904b2487c88f916b232a4b442fe8a4110465dcc15682af07ea0fdcda6990caee7487c12c865922d628fc25190851e160f3485852eb84b20234b2e92eb2dbb0444b6e56078086620493051f3864247ccb0397732c8a5ea490f8659247a1f2c52082590756590ca659600af53487c32c923d0f965ea452084372d363ce40c2818904b2487c3e58a412cde17f43e8923d33ee0eac4929643244e3c0420a938eac8b1c8cb2259f7948248f412c921f33ee0eaca0c964335e626a478089fd12ca258480b902736696d3eb64989ea437179cd5a5645ac8a39dc90d8d631bd247cc0c48183030e581caaf91d12a5e165c32c8c6527b2096490f92cb26c20ebc5f29b5b369e608c98e8bcf196231b497893df33224d3cd8593e51e523d747b08f632db63cec79c9611337a418ca1e95db32e232e4cef96891c9e5012b44c3af243e20bcb4454059b9236d46b191d323c24fc471a8d7930ba65ac6e88de12e4e4194a0295d536de66246c18d6d30525a048938f529e53486c6b191f3030e487c2cb96072abe4d841d796452596060cda792f10cb231949ec8cb127be54bc5f2931d18da66449a79b0b27ca1ce4bb9825936b659e4c118dc91cee37a48e88db51c9e3ca482b8f4d1e963d447a490291ed21564d9e90ad26f64554a0a9b3918a2243c9898f27335a65c44178cb933be04cc7a95029a3e6061c90f85972c0e557c9b083af2c8a4b2c0c19b4f0ea21ce4bb9825936b659e4c1190292c3e486ca21865924de59447989361259655fc415882311fe611c856852b28263fb47fd91c333653cc6520966f086e69fc9118fa11e620f3c85290bb21013ca6a21818503124e3c7808375287a3ca4dc0849d1582604422d81c7068d6e06dc09811035e1172b22d6072abe47cca2197730b2e283439c921f04b24d84dad96792c8a0ebcb0f96f31e76584407d943d01324134a6989f1217a67a481e8f2f22815bce25196072abe47cca2197730b2e2834db493612596587c90d96f31e9a3d2c7a883af141a060c0c38597243e608c93796513196290421b9223347a1144ba5943cade709641d796f323e53cbe27e9764b19755fc4158823308e632a937c3472c9a6ce428381d326255bcea21818503124e3cba58375370250f4b79981124de3cbc89d81c9068d59162cb8a0d0912591290dd1f32c0e557c2cb8391072e486c50684a32ad1486e0c28189271e486cbf193c4aee7581c51f8397072247cc0c281892ee65f8c506938f27895dce25185972c0e557c8f98a3f07220e5cbb9921b247a105c550818304b2487cc478a3f0b2e581caaf91f307220e5cbb9921b36e66c5c1e1818503124e3c492923d2886060c0c3881f336660fc21a9811216a0724b06588f9482623ccc09810a78b060c0c38259278a4c64c0853c5ac1a071c22e5b73a1122064c33521b830a06249c78183030e09649b083af2436127456098112c1a071c22d521b830a06249c78183030e6e04c08960d038e1172bb9ca3f2c0e0e5c550839123e6510c0c2818903065dcc2518f8b247a28fc20b921f362e486cdb989f113aa6aecb14938f089a21e4b2a988f103e632abb9ca3f094655a28c5c87931956dce91e9b72ab9f3e44c995569aad2581caaf92050b2e4d8c9b0839715420e448f99443030a060c0c3882b1046573c2188fb931963e04233964cab9f165caaf9361104620acd7392cb0cb2487cae7891f231627c44b05569acee2902c65c9f12282444cc655645a5964d841d79644b6b7032cdad56799f2659e2c77db4b2be659b4411910912cd3bde4929896a3e7128c8f9557f900a203c9b051f38cb2096490f919522d6447c8f98a410bfa1c8c968957f2c0e557c2cb8ef725a255fc4119b4d31dd3bde9b08819369a63be0d798ef23ad55feb03955f0b2e3bc650690a31de22064abf588f9482)) (q (ReplayFast.packedGroup 6 0xd6480a555fb5ea290c34a92d135fa0c842cb872d22324d84b59955f11de2384a799aef1f523e4ca299aef1f520264a7992d122ca1a54a398fef25a24afc1de98192a8227f487f86e530d25542a29ca3b082e514aaa8c95d31593e4e9d789f133ca1b92b5adaf50e72290c34a99db0b2e28fc90f8731326e5ad47c98f910a2e5544bbd974f117a16bc9bb85592d4a02d4a6498ccae9f446486256b5b1ca290c51f99db260e28fcced92d135fa4afc415921f2d6a528c94890feb5bf02148805307b5ea1a5439c85970e6228345038a0b260e208c47f88bd04aa5d8cb835307b5ea1a5439c85970e622834983921f35be5c1abb1c925079a0f3cb9699b32e0a5d8c2af974eb5bf446434a8739124a0f3cc7e903d29a64a442af825528b643fc92197631f5e6cec9a653078d2a40844fe9818a0ef43fc92194a320ee4d32b5ad1190e722aacaf29b39269a4a4492158e5894606a4ced98e504b628fc82396b50ca63e2490f930706425ad424498b31f12186cc0b8a432282685a983ca3b260e4494c0b80970912290c1909adf1f223e4c2cb8739243e283488c986d2aba44049bb80850ab2557cd7596832ea24a6ac72c1a931ca4774b5a99db302e290c7c4873906421224c59891f228226f47e18fc9336256bc2af9944a9e3186c8a09816b1cb06a4c0b832114861224c599a16a3bb5ad4ced8a43147e487c96891dd35fa4afcc7294f1307e060c0c390ff302e0c84226807b2c1953c67c48a3b0c364504c0b58e5903e20ac521859726722834c0b56b594865ad435081b123455ad62cb9af50e721cc40dd8a0d234562963508a0d35796a7697899dead8348c4d9d59db947e29041548437243e128cc2c83f935fa0ff41e6969b059a0b4416494472e496bd634a98fab1531274c545077b6725792b12d625148555fe377856f351558ee93c903cadef6624d01559b8b2e2834acd4fe59fca1702cd4d3c133d54b367c9910126ee02149665591b4865642adacd6d2b6950c6cb8943121ad48eecb899d8a98b50d4880cf93220166ee7ca8f9126596dce21b9b3eb27f412cbea51f3b6725d92d47c08d022203eaae7cf812b9d63eec7d8a42ab6b582cada4f8ba8be1e2c4a958fbb1f648f432c8259243e3e2cc7d923d0cb2096490f9a8f0e721c7c8f998fb247a128cc9f872336e6165c12c921f103a207c190911920c664dcc4590410ab266eca6288bf08e606bc91d974101ae66a4b4b5a8f94820eacd474f8b947e1f2c52083ab351f6164d4751f3b1f647cc7c58a3b13aa618c8a09a16b1f71c8cc7d51afa35e4532b03d60714754bd6cbf9660b1f747cc51d87390bce63ec38f98d4b1f7128c2cb98fb35ce359451f92f523e6313c5f290c90cb23194d1296f71476096439c921f0e3e5decb1d92f12592389c32c8c6527b24d3c9f08e4f064247446da85971bd24b2c9b093632afe372441188ff105620bc6c88d7920ee1d643a887393632470cd7a50779cee41dc6589b0b27ca4fb48f093f127f2676cb938de11ba265acc2e81af33be32e4cb89b31365e11ccb83960d079e0f340e799c0ac772904c2c82a9351d41de36b86d32fb163ee2518a3f2592238447791f314764bd42f396f70cb2096439c921f0e3e5decc7d873923e64bd438f977b1bd228fc96488e111de557c6b28a3b1c4e196463293d9189e2f94864934f27c2689472796f7064247446da83af075641dc5208d7925e21d443ac94a12c762494b608cb136164f94d4e8259137a6bd4c5296b4b53b39dcd4e99b331fa20246c893ed23c263943d68cb91b92677ca7858fb8ea21d64a5098fb124a0f3c1e6970501f25804049924321fe40fc9a69643215a6204d4e8527264e66ccc7e929f13061ea4bac95d2b1f74b241908739257e4b4421b8a412c765acc41199b3123e5082cddc6d50da25f62c72d971365a6322d4ed21f25a2209c4c99a9d31ca2592b1dd2c906424afc968942135eb1d643a885e713aa247c4de9af5248e58eccdd98fb1306651480392c0ad831b5c36996b4a5930f0c96452f589465bdc23783bd064247cc51d859704b21ce490f92f5147e23ac2839ae72d82616c97a873923e628ec51f85073232157c2cb88eb35ce487c8938f4325aa1c7c88e87590ea20ef432c90dd2c3e4d844e289bd30c642f48a0917d08de0c84da1910b081a6aca8bed17d086e488cbd597db0d7a569a8beca3f148220ac8be88230a2e6de49bd99b2b0b73f14c2d91d513fa6d6caa59127038206fc7a1997f274642f4b269b0f14816d6edad965d06b246629bdc979207945262ac91492cba4dea97ad6f7077a096490f92bf2e5210d421482af055a09f42378321224e4bd483c906308fa089478f997f35c25bfc1a6597f86a60d6407c56f7a3e628ec7d98a410b2e239cab385650e725bdc4f085e70d8e65fcbf199450d961b2487c9489078610c49b65489a9121e8c836597f8b2e15947d98a4111ce4c44cbf886728e6434c946971d2d0d581e2f398d4a0db3bccbec571d8bf25c72b7bc3bd09465bda8f9c5970cb2096439c921f23e641b4b03923d0f965b72b03c7232c0d5b7652083ab2dba586a936c79513c2239c2b28739207e13f4d159a0f31ae418c06480b1018e46a4921931324460fec83a8a410d8e49b4a1b936ab1370ef4aa95607ac0e165c8f988e72ace1594836989b35ce1ce490f93612d0e) (q (ReplayFast.packedGroup 6 0x559c81e8fa10f46444484788b728ae51a48d48a3b1486637c3e59ac136961a5490f825524da5f5c190882b2ec65082cc2cee11f426b04da94fa194820eac7db98e51dc223dcab39af5243e290c7d9843714763e84d3f9677288a503ccc296df27420264c2c97f4adbf0eac90f903d28ae51a490496df325a61a449283cf056a40dcaa18f813456635cd095985a97a55c478197f3248611ccb675543a17e550a7dbc4a31f6e63945218ee111ee66143e5921f335e0ebc9a3886b10ce61b47f04fb7b1ca3b8447b99853582559c7db9a2b342a6d2c52185650e72637c954946934ee5f5cce183af281951a64919468b30b2904c2c9984a2cb1e444ac4ee19dc2165c52154bd8d2a52f2a78d9d7207952f637794bd313d3b862518ee1079e0f34a78869535ea639419091650e724734c0490b12c0d3b8634a9af531ca0c848b28739239a5082b03ca430f9623ac34a87391476581c77085071316179ccfc8f89354a66ec85695f50a565044c28892533ca46fac28c98b14861f2c475869525f2614481091b321e64234343868513d2277c7d4991ab0136bd4a78869531ca459452187cb11d60c8439c83bd30121044d888ef123aa3f144fe902124a21f2c47592cd2a1d49469288b0b126224ec49b989b2c763df442087a327064c44aa751cda39a20ac77852518d2a408439c98fd30a263aca69855f28b649447d79b390b5d602652187cb11d61a5439c8a3b0a0e262c2f394a533763f14cf2c9fd204261443c8884110013bc652187cb11d62834db492071de2679439854a5948623ac5069b69240e5292a78c4a329e22494d2654f1a9e20c8412d8097148660245069482b013639452188eb09124594190921f2be6602441592cf28863f0cc7754f1b1ca4594521832129e22834a4154f18e7228ecb038f8914861f2ca78961eabeb57d452151658d2a45942cb8a42a2cb128c520985914824594b3b95cf243e290cb1183ab31ca59e47cb8f7d0f2225ccc568a41086e64b4c3483cf261e024caa058adb64a62b44929b172642214c89e81af23ae0d94a7a4f97ab9e290490f83ab35ea534ca2d809929e959e65209677086e487c1d58fa131ca3dbc19087392cf23e5c91e9953035e66d2c28d4d3207a516c2af8faf30a1459652095cf243e290cb11843731ca3dbcd7a87391476581c283898b0bce3e24cdd916530b228ec4c58a4107564be4a69945b013253d28b2c5e70e722494a2f916507f2156491e94b5200a24ccca25623875663947b79af5086e0c8439c921f08de588c1de901f34fe488c91e8a3b131a101c20697fd0a0e64f499294d32ca2516cb26809906ee0dec8bd99812cba03eca6b968a9edf23ac5214f97b27a2bd47cb55cf94826164cc25311858654eac6cd8d91b79564e7bb9592ac6f31b4b1b540993f6408290dc7392435660ea79944a9f87487c2fe865722d5456e8ad9038ae774b4421b93689f2f3e5cb9d56df91d664f481e87912dbe4be2c9ecf9732794c1e5038a0b11d6165c884521ba8e6486a879cf771ef6518a846cf7b26e646cab1dd4d32c756cfeb9b83fcb1cb128c521859731ca239cab38565147e1ce4d9f8a41211a241c41188ff105643cc9838f890ca63f0cc729b3f148228fcd609afb055a0abccc14fc393c23f0ca228a43289e27842cb88e72ace3e2485694090c4a1a542b287392622281cae78f6f2eba188c81e85e70f261b1cbd0898329e54c1e415859711ce559c98350f3b67e29041d79ac1243e096ca9181bb017e02f492190f4a11b6394d9f8a413582290c2cb88e72ace159451f8739211a3e2487988e70b2e0ef4d7d967b055a0abc93099f2a1e72784a2290f3289e278491e881f103262dc435975d2e5a40f477b94870f265e7c51d50f3a68e3f0e43590bf28be3f0c8799944b16f207c7c4988b33ca517c7e198b6a11b2904521859711ce559c2b28739211a290c2cb88e70aca1ce490f92d1103e6bf49a3886710d64afc88c83cd20ee0704c9b90391f02642c11699c0a11b4c1c88c8a43049e06ec112944f326e08b4c858f81207242fc84693470db61b64d1955cf8b2e1ce4a2f947333ca573c4b39231296d6cfe51f843705526cfac72c4a3148663949788cb133b636d46f48d65147e4744b5a865318ca4f649ef955f1eee3de47ca8f912fca4a4c63c94d517ca4c7463696372ef26c2c9f29adf2316240c411882f1b9235e49f691e127e26d8c7c48a43141a27c4bbd5b639cee4b3471393f936c65c9c6f08dd132d66174cef8cb932e2576c8698bcea31728fc521955f33b66394b5a9adf2316487c39c8f951f2253541908597223209548319701291641042ac9101298a11cc068924325ea4e5ab80d0c51475522e30d947331165bd421b82a907f94b367c883210b2e1ce4237827d1f8a4b34b26839906a60d64a4580c501a25c028c5cf8935ea290c34a8597141a446c4f893eb2316450443c88191052458c7c993610dd65282d6fd9db2abe28fc7ca8f9129aa1ce4521859725a220aca469b1135fa0ab4157911920f26c24d6f9a1eaabf0c8451f921f2abe06bc12a84732e0e60649489741079a0f3c05f99c132fe073c80a555faabe5ad47c498e535ea27c45218a0d0d2a247cd2e8fc9228258a2bbdd18b27d555468a089d5342d557ec7296b533b628fc4cb8993105620c440f955ea8a740dcaf1954100f6) (ReplayFast.packedGroup 6 0x40249d097e7360e56b49f68c6521ae47849c48cb933ba4384cc7500997ca4c7486d909b189e4324bbc93e12662249456083bd25f2529cb2787370bce605452093071aca6c2c9f28cb1363e37a4804981717ca4c7486d8c4f21925de49f09b0b27ca32c48e88a390b2e2f3c5208e4f1af21cdc34a92f1245a389c73b8e351b921c7c391875730d63194a188cb933be4fa4c2e97611472179c39b89e130ee5cd4d4957619b6a5d848f099eb33ba65ac76997f5218663249c45009879a0f3c73b92f11c9e28e45e781af338236d46bc900908ea276c4ef98b329a63b4cc7e93ed132e264c8f0921533ba435c7c054d3a9a60d4c0e79660a9a74cc41e683cf2e0a1a5456094d328b60264a7a5009a66224941de94a7363e28e439b85e72c9e6054520869515824be480497db1312260cca29331124a0ef4d8f87370bce605452083cd079e5c1456083af120e23fcd77809929e96516ca298fd24ee445ca515945a6620f341e7970504aa179c39b869515826514b1d808520964154c0c5453a86a41e4b565117a47a445a82ad055202953d6a7a805728a540264aa900912ea58ead8fca390b2e179c39b89e130ee239c2b29b1f32894c1e51c85970bce1cdc4c5968b22aa4c1c7c19aa511d61f2c7f4855928e66d2c7f7509ba6620f341e78ac1216160561e683cf2e0a0954560843705525cacc0a909b07560174046809324865c94afb988122b2421cc7c564fa94e4be4cfc90d32c9d529e51d9331079a0f3c56090b0a94b02648b65331a1a64cc448f8a43141a275451c94a50bce128ccfc96392aa2529c30e9b1b362e56a2aa5ca390b2e28fcb27898b0a0e552cb4c94630c363e7c782533189465c1a7b9d3c933d5529652184a3147652947b993312572105cd88809709126c5c97c81bb06426b8cbff809704aa082ca21533189466c5c998986d147e025c506848904aa661451c88eb35ce6ba4520950f06420dc41bf908f36da627cda79891340a44941099a989ee73dcc2518a3b082e689c1058213017a4afc96b95ecb44f128c12a90c49ee7128c51d8f73035e689a7b9cc512bba436c5f290c92ef24f84d858d6327ca28fca3494a5281e47446da84a325f24bc4658891f13aa1a8451d9b17245a4cc4a9799851c4e372451c8bcf0e7223acd748a411af26ae496c950f1c9e4fb48f093f123da38d47b98de92e8632e49fc8c6533be4ffc82d8dd11bc25c9cb3a8e391c8e4aac8a9903132d242cc7228e371c52575483f999d1ada67ac9e08bf717ea5b2491895931dc661d2d74ca3f123e2754251998530b264b4b079ae9298e3bb2a52c4a32e0d609e02b955cb30b6614c138a4136a62754a5284a32f766aa2a52ca3b33f2290cae99a16b04f128cc178a43147e609c50694bb2949609ecf081bf0382609aa52ca3b1486165c4c594a4b55328e452185973552128c1fd8a43094659ec51c85973552449cda9940f06423b84b478a4313aa685c43b88791472449c7f0825521895a3e51f82ad055e1004214968f252a67142409079334e54ecd09568f94765a3caa8553ba0be54eaab7c40d08ee0e74ab755d390f22834c4594a6a94b6c4c5218737294a574c9048a4107564522a53c5970d4221e443b9141294e63ecb47c61d2d1d574e52185970f96529639b86a111d65294c7298fb36b9605684d8093302948165218a0d26c6481443b947caa770e44a9d57438eae5d0a7c5d0792271684e83c9a13338961ae5f2986b344a165ca478c64a4374224c39567bb0c259ec51f982f14816aa620797db08226aa2bcecfb73309423e3d18841211d416e6b18a3f148235e496c998ea2930954db488eb0a0e45243e5905aa9f735b4cce5b43afc66d0aa34ca0728d160ce20a9832a5f33b84cc24f73b09227c4cb890d71e4e2fdc5fa95ad18ca5b242fd95aea60f4c1c8aa5875b0ea2902983ca390ab2157c2cb969913166d74983945f1ee61a7430d92f929f65e7490d53078bce28e42cb898b36ba4c1c7c59038aea740e4a39968eb04b17ccc124fef8bce428c9b08fef11fe5d4cae9902f28f13bb6da79b6cac1310dc02e83ab04b64a248ca96091dda65b2b27ca390b2e28fc8aa88eb36ba1564b279a82aa6354c4bf397cca85f3724a175ac39ada628ab35c9fd2cd550bea1798a31ba1680e6e491d127e1628e9f398a3340556b65fb85bb17e9510e51d94432b5a6b0cb6591251e2a07b2bb0d7612dbe4784ac45a13b34e4e3ac3ad11130ea40f282ad12500a265fab6fcd791482690cb6f5ae394826b8c82a59a1a22e43ac1d799a0b1af16ecab64f81b2d632e4cef985cb4cb35bc6c19a64aa87331c37e8cc4afeb3b6c76c97d4a7433dd47bb97b49da73df47bf97b49da33b4476997d4adbf65acc8195b4b3bb389c6e491d133b95d8e1fc9869203e249497c57cdaf9a57e2953cd6334424a9cd0157d784f257e2807c1b321d2403a936c37f2cc15546cfc9550b1bf1464aa75939b2725752a34c8e92cd95bb62b685552dd93e86a119a74aacf0c848929652a9b75c9c73b94dab6e70aa4db956ada4860f3c05880772d5966168698a38b67f6cfc1fd4f058e6e262c7825af5a8566ac2b42ca430b365a12a84ca3b189e54c4a844ee1a3da3edac72ca43141a45049b14fb79f6e165c5214fb789463edcc728ee135ea66148d48a3b2ace5eeca5e55679dc26614a2298e511ee)))) (q (q (ReplayFast.packedGroup 6 0x28f464e8c511476318c793909b3006329465c99eb2b725b62ac0d96f2b02426ad36cc9d179e600c6528cb11972318c51e9a6d1471495664e8bcf3006329465c93d527fa506c51c99df21c261f4c7f5a3b84564c52dc1ca391482460c51e9b830c3e188439692c2b707128caec9b830786121419091beb7070c84dc18a41147a1d5ca40851b133657648c19a3b124a290ca2796e534f627f40d7919cb47728f43ab94810a36266ca6f85fb347649543d187a912be5b94a8a94f0a4ab28f43ab94810a36266c92a9a3ab7070c8451c8a3d1482460caec9b830eae520428d81a90bf6266ca428925079a0f3cca08a43289e5b9412897052b2e28eccfc97d336fa42fc9d65255a37e1ea44fe96e534f557668c18a4114726b04aec5ac5b3be6b148705a67947a266cd335b7b9476313c9829b7ab2fb65f495558a3b14636f2d30ca3d0a3269849ddca3d133617ec8b058638bf648c48f75a6db4da576cc14987dab5a61f296dc55b321557668c18a4123da576448f8a3d0bf6266c4f8896912e225bc96d87a913a628e452196933682618cb5693bb24aa5a7c2dc85b71e2d5766c3d8a3a9e2f28145048a4eb3273eac7bc9422b54728fc3ca898b3545691e51e85fb13361d5cba489fd369a1e8c3d496e52532675cd729a5d207a691c4928fd11f525b3c4119022a307460c25181af3326290451e8f170e521cb439198172e0e46748f6892513fa576278bd183094606bc2399993148228f451c8f171486165cc0b9707233a4a4419091ed124a27f4ba087572b3e40fc4cd85fb0f525b94a569a5d1476694401d90189e2f128c0d78473148228fcbd3832128425d24d14892513fa266cc0b8a4311d61f2c3ab85fb2b3e543c3d496e534b9426e5e78a39213665ba8c1d9931472290c3558a3d0eae5ccc51d822b2306105c52091ed25b63eec4cd891f0bf627c4844832112d211ccb178977094606bcc068f17268a4a4482395f7266e69729a2d12536665994b0b939d04f26cb49a2831326c20eb423e99071032448a9b0ca3d0eae28342cb9361240a208ca405307b3be56e49835183947a2904cc98a39148647b4b73ca3f2f4e5b9c8c1891f1336566c47587cb2a1e28342cb875725b617ec4f8908935ce58bcd2e848930395b6664e8bcf3006329465c8a392db23dec7be950d1ee55b6664e9803194a32e46318f27147a662cb6c90089ee74a4c7b95009abae61f4cf55307b3be4384a86998b32dd426ea8093c92db23df49495a6b993a318c51e99eb34d6575a7acce2b1eb1664e8f68a3d148236d4cc993d5193a4ff4c018cdb3186506ccca940123c23294631987b1476313c9828f27350a5b7cc1ad22d147a38d425181af1f7637248e8984f1c4e37a472794dab32761ec8f68a43148228f451c8a3b2d265f048a092db1336247c4f885fb0f5247bcb569b4128ae164428c850122c21d743aa94a121462814cc9923130694be6b8291b8aba748b4b3a5b41ad266d028a7ca3914765a4c51f850713161f2c47591590bc6453c2c8914cb02b4a4c9e456adaf825ab2b1cd44721fd618e35891792a971ea4bced1131336461ab56d1f720714f0e8e398ecb4a328f428c9a50a8473274a11987d278569b66588cb9305269b4d425803a7aa600ac90d6933241628ed3294faa5fb416ca7752b1879a0f3c9584edd90c23b72958d24525613d1e2048f46a557623472392ab27e6477c9fc8e2929d638dc97e53cba796477a76ec9fb1db95bf624c846b08b95376d37911eb3236644c24585fb2de617c78955a3b11a48b4ad1542f89464b22d01da431ada680c6c193f933124ffca1794dc9dbb1eb44818edca7cf4f9cb7e98a2aaa3437c98196fda5b25bf2cbdd97b2c9f0e2c1c68a4cab474ffcad15991ab1651b29ded0c92b164ef2ca1d3f132d64fe4a7793ff2e4e650aa6dd3f129de4fe4a6d55a3a80e391cad190d8a9bb501cb9394dd21b1568e95593d0a9bb53749e853e19c524f82a00cd7914824fb4c8191d2a9d753aca004f59a9d638eab3ad67528014f86b3a8e3aa7bf374c6f153f59ba24fd29ecd3d927bd436e86d93e0b3434f649f053dba7b64f82a03ce77280d4f4e73b93d2a7a339dc9e8531b810a4c6ab04d60914794d9e9b399a0b2c32494cb0533ba67640e2c1dc73730756ab67ba9aaca5874b0c5215171a5a245c2d16c8a53459543ea878a3eb15310ccc54553d864254f2d95c5913655404e7b49012a43321c490c4f5b9eb63d62ab7c49b2add60ce24b9832a51b4a3451c557d856a55f2c12c5e330496dc60d99b70a1af435cad15b05854e6c12daec59d36b95646ac896dea1af612486b5753aba25d4a9ded3bd33214596a2b91652079529e8f093f2a9f728fc6b194faa5434a845205aad9efa6ab2cc1c69533056b661809ad8b513290448187cb3511526651d8505293159ceb289672b63f5284965539199624bc49c8502d890640b2c6bca390a06635a998d3310786290cd8f94a72c9e4cc4aa88455207e5ab2d8fdb1f294e5e7499889252c9e2754aa58a39141a179c39b98632c726054ae98a40b63f0ef499854a7a662128c1e683cf216228eaa29cfb907f9593e521964f26620f34a298321302e593c9988ac1124a0ef4a539b1f1bd236d497c87370bce6054520909b260e35945e78a3917ca4c7486d8c4f21925de49f08e4f1af239dc6589b0b27ca) (ReplayFast.packedGroup 6 0x21c4b2c919b1396241447e86ab2996431412c8255147a67d4a3e873134e22654cad5703b0f65372c55d2d1086e62aaa6ec4a329b9605602e9a6f23295376a6e981514865c0ca9883c3279954c6c0a9531147e28ec4c594dd148658ac8d78a41302a605ca6e8a4335aa28f451c8a3f11d628ec39f859736d65a2c4c58507247e28eccfc8a4311d6262c283923d0fa2482c90496a9208215c402e843713f6290c2cb8a3b0e7e532c12a83f922665eac492924322da5c6c8d69237207a16ecb74523fa1ba6914802872d295648faa98d84f1c4e3724a6e8e4f1b6a11cc8ce8fc723a25b3c4928c9d189e61246588a3b13fa48b471a8a39147e290c475873f0b2e6dac6f48d6327aa3da49fe941b27ca54c451f8a3b1316141cd919b070bf640f4a2b91b712c954c651e8c6521c2474c8f094db2a6256d2b81ca3914761cfc51f97033546496cd2d8a40a35f28ec51f8a4322aa28e42cb88eb0e7e1f2c99a91af1f4e51cad6ac9fb147667e451c8597147e23ac39f898b0a0e4564d6a99f512726a0a92dca3b131628e428397f924b64562a6ed4dd230660542399565017a02fc1909740a9bb5374521514f879a0f3c99b54dda9ba28f451c8a3f11d611ccc0a8a3b1316141cb67919d23da0eac9488925079a0f3c92189fd090211f4987970500b217ecb84976d1e3648348ac914f045e250c833913eb02b128cc0a5ad5947228ec39f898b0a0e185cd6a4ff7ad5a56bac0aca3f1476262cc0a8ff7148228e451f8a4311d6165c39f9b6b2d16290cd6d8a432e6628f412a83ab1f6610dc02e9a8f2512420c2fe91da9fef28fc51c8a3b0a0e290c2cb88eb141a3fdc39f87cb235e6da4a3951db80ba10dc1d5832108e647b48ed85bb022a27c4ad7903b224a6b72c0ad815349a0f3c1e69337ae0a45bac9fc251349a4a441e683cf327e4cdac0ace4f1ac64f5464e8f6927fa313cc24941b27ca336ccca91d3147228ecc0a8a43147e23ac4c585071962549c7278a43302a389ca6e8cb1189e336c84d93d5193a4ff4c24941b332a358c6b6960b17ca318c51d8a3d260a664c9539a212f823da49f291d3260628e451f8a4311d637a44c591ed23a238d48fe93f3245a35ec9fc8ed327fe36fcd039727311a391ca8f8e451c6e38a48ef9939285246c46da5527948235e496c9aa30f96549cc2e90df1b6a2f9484d90052e12416ca7d914f18ca6a84a848fa0b54336fc6f48a431c4e28fc8f691d11c6a4fccd03922d27f25c9c9ff988d1c8e547c7228e371c52477cc9c94291b6a6a848d854dd947228fc4758a3b1316141c21b805d04aa5594b8491b5017e02f4db5924330c2691480294ab207a178c7ec9185235a4d6c8ac94dca7af5a349eb5815b02a4ca42388a39147e290c47583bd094628ec4c5850704aa61849929709236a4bdc802894b29566dacd52903d34de4614c0d8a412ff60c844068807369a118ac0ac3bd09464ca451f8a3b131628e42838a4311d66184a5a970912964562992ca3f11d661849925ad59ffe6b52b84d63d0e7e5db28d8ca3f2e065d5c9045329947a460c52184a3147228ecb998a3f11d65f044c585072eda58f48ac893b1296178c95b9283264a4ca4d4183bd2d5a48f42c883f9236252ac96897092e594af6b829564a25b44b495e5509989e2f3c51c9509302954c66278bcf1e4e3274c248ca5197228ec5f292e936625f9ca9899591db2617ccf552e99e4e3274c248ca519724ba28d7ca3f147228ec28391aea7872f945e793d5193a4ff451c941b276e4f0c9de954332a15f5611397d4aad740e4b7285f5289544d689a956ab50b32746279849194a28ec86b90cb305256e464e9a8530525434a98587d864202041be8346a7874f5464e93fd28364edc9e193bca5d365bc97459439b6a4744ca150e1993a2f948648ca5196232e45e793d527fa506c51c99df21c261f49e4509b993a2f948648ca519722f3c84d9829329a4134c7691c727916cce1909b32b05f128cc17509ba19232945e78a39197260a4ca695433029422e2519564b587128cd3f582f877a60ba84ec0bf21394ba65f28bcf147267acc3e94feb4e31aac51e875734e13da69fe90daa67f58f439f933eaa735644a9c996ab1632f9465892551af66174d3698b09da72f947694f6b94863dac7b4859525d162c6c589ac2a0cf419c994501fa61e407a952d651010a22241a35a6d993a600c6528cb1197269b2768c5950b223b44bced79d20713b462ca8ed09da7664cc954ed18b22444ac95cc9d179e28e4c958ed11da6412cbb892a4b4db6534d369b7ab16335b4c58579d8f56461abfcca390b225fe28feca3f2d261f2cd228811101647f4bce58b19af6360cc5857d5845e5672768cc9d32565fd476897d531da422ac9fd70521396dee6319b7b147962c664e8bcf14726624c588ed331fe4a4cb71993ea1175b8c8455539993a5fd47688ed331da6554a9c5a3b834668eacc9cc9d179e3c9ccb79993147157a6af48a38ab0328f464e8be5147632c46318bcf18a23c9cac09803194a32e451c99eb21365434ad69a6aa307128c8f68a3d1482460caec9b83035e5b646bc8bcf27aa32749fe98032836336ccca8ca518c6313c7938a3b260a6a14d2198c32802554451c9aa317ca11ccc0b8321252260d4ba08cb127ce02fccb79a6534c2508ab6cdb8330f5568e71a95a2a137)) (q (ReplayFast.packedGroup 6 0x3dec7bb95af13164612d7fd4331af228fc52092d91ac65964d7f8a392c4a4cc451e8be51b920c84bd3948f0946520aa47d3d530065de486d8c63147a28e452185971bd21ce4d85869533de523c9f28e4f0c3e28ec62893ed09464b0c79391d91b6a62d471a91d523c24e44713985d245a650ab51c9fb0bf61d5c8de570ba9066c2ad23d1d91f8e691ad7fd4331482596451f8a39148623ac3e5987b14765e2c3a485071316691451e82550946539c8da80bf017a0c84af9914d2d8620344039185369962d65e79803147262d4cb88bf717ea5b8c2da998aa86750cc2519aff147228fc52196592e165e2cc8a96a3240e122419082512ce26754bb680bf017a62a41bb837b2e7e69ca903ca4311d6481c4ea88711ed65edcd5d56a39472128c521970b322a23acc2c84892d46629452156a386425a8cc1683ab04a24a3cc0595230bf627c4da798d705de583ab85ca392e160c842449608a867605cd7f54ab947e52ac51c570b93aa290c43896bf2e163daca195affb5fe5964d898a39147e61ecbc55affb5fe6c4c51e8437094628e451f8a4311d60174a7382552eda447c06080bf017a58f4921986108024e8c9b18f4f02b2410c1928a3b22826604a2c94b531c211cc9525affb62628f42518a39147e6bfc91e82b3056a539cd80961d079e0c94a105aff947a10dcd8984a307f2654c1e69afeb62728e451f8a4311d6596439c85970d2a6c4c9039abf147a5cc4cf79743147651f4c22855922ee47dc7cc87e336496c4eb2c8a391486165c39c8a3f11d66c4ccf798590c3e59b47c2832124ea17ec15a92e32436490cd0f9041012651f47fa9b612ca5486e1909420a4eb28e451f96593626290c2cb873933de187c7c2832111d61a54a478a3b308a59b4c2c84a30eae49d42fd99a70756486c49295612da651f43c58ff536c25d24b7e98b308ce63d498085fb0eae1a54d0d8a4d01324144d7289f735dd6afe34a8a43266221c4b5f89f31ed66afab29d7490672594adb0ca3913fa6d34ce989992211558651c88eb208245dc92180592ac1486e1d583212d9e475cbcd846b09026d3482f921a9f0b290cb5f9a62b627596451c8a43147e28f421b93312d7e4374d31923d2086128c1fe94af30d20f34d89825533820564c0d53799472157c3779378a957140ca6394ab1f09583ed92969f25a261a2980c43326015e2ebc58a3aa2ef28e42ac9176a58f28e4283874936d64b1c060960eacb3128cb2c5429a8526d82b81d1d1340d67f68e893f2aa431bf4a9058e792ea639a9c2c981270953763ab85fb13366972b2cd65907865abab2cd659302e5964a6e822b2e0e0f3c1e699c133fa59648ce89fd2e0e0f3c492832108e632c4c278e271b925374727922d1c6a37a452197031ac628fc9ea8c9d1ed24ff451e980323061d5c2fd8ca52836616465c93e522da4c1c8c19859147a17ec3ab8a391486165c51f88eb0d4e1aa43928711315e5f7c1d7919d13fa5c1c4928a3925224c3cba08059241a5584ac35307b3ae1b9436e93071fbe0264aa194931fae5e548f7954133be65cc6bd930f23a60204c2e9869336e437c9399942a60f28fca6e970314865964cfe916d230661649ea8c9d27fa600ca0d8cb1194a32e451e85fb0eae318c8ce89fd2e0e0f3c1908473309e389c7278a390b2e675ca5686dd18a202647939541260e4c3cba08d6327aa32747b493fd3006506c9f291d32f6a460c9168e35147228fc52188eb1bd2560402c8d6d2ac2582c9819a031af61f2cdbf516da306616451e85fb0eae46744fe9707079e249419084731472165c47587190e5a1ca48b697df34f6675c04c945725a2266caa09649261e497cba059fda9ba5c0c51f95392996431412c847304aa290cb158a39147a67d4a3e99fd341e27ec51c88eb0e321ca4a4990c732e641647835a0fa1ba698c90590c6b3fb28f4521962b33ea51f42fd918313f628e42cb88eb33fa4374d31920b12464cf4ceb8fff349240f404285032e26494acfeca3d2c5667d4a3e85fb13f628e42cb88eb0e321ca4ceb97df28ae40f4c6d87911ffe67f4d07945eafbf28e4281971326ed5966a6e9659349a0f3c1e697deacb328e451f94dd2e0659644ba8f7b1eee247c4f885f32d3a25948f792d114826b0c2f989f10d56412c52188eb0456616486282592286524c37280992eee3f5caa0812b2f1e570492189b908a255f48cd88992acd5966a6e9659349a0f341e797deaa7308aca659314acb35374b8196592a724f0c893825521894f0e713952f2cb247446e48a43281e36d44f88cb1141a393c9168e351bd2358c51f8bcf27aa32747b48a3917ca4f0c948825527ca4314c2c9119017e29046bc8b03120e23fc92192d92dce4fb463291e127e254fc4c3898b13023bcc62892ed248e4384974929320b653ec9e39a7535d954e6a6e91d11b92290cb81940f1b6a27c43558cb114722834727922d1c6a37a46b193d5193a3da49fe8a3d18c6600c8c1973325324514b738ca5283661146288fb11af632e49f28e271e4e5ed498393ed30ba4784a9c94ef2e4e4aac6e68dbd3312360cac08d6caa7f32745e793d53322329465c8d791ac63da49f28a3f14824b649f691e11472290c475950f245a38d46f4954f2a7e3df4cef929320b6576c78994ef33d65c9ca7d997cacb3290c48f8a3f147223ac5068597240e) (q (ReplayFast.packedGroup 6 0x28ec2ca91669eb7095c7ad56919396278c4e455e78786121419095e73219459e27d91672d216bc6c269af102620782924c32924914b7e96f95daa3cf479c81c55838786560aae8d1b5214543c687895d11dfd5d4ec459752ac9f593c1a1597b84f265eabdbd7b72e215ae6521988b2d714ef69de9802ab070aa4ac15827817e609ab13c3ab00ba0aa4b13565988620ee495f585f93f6639abf1d7e32c4950ce0d79432a29740748a55509aa124134c2f576b97ca435ad7fc59529855e7695e8c62b1b737248e894eeb0e70964125905f30e554664fd99d725a210dca6f951928ae636a8f3c5f523cd40ce8198a4ea50728fc4c5878b2505444e889979cb6175d3410c51b584aa46d2a19d433094a6c2cd7f8a43141a0ef4bb55affb5fe5964d859433094a44245218a0d2eb668c4bd3848923ad5e9e51f965936165d6ca198a43141a6bfc4ba85e5124a5e9cbc7575bb61650cc521975b094a2834190847308b15d6e51f965928666bfc2f28925078625d4bc7975b2cb26bfc2f28a3f124a6c2ca198a4312ea5e3c23a9109141a12947e39020aeb72904190975b13fa639a810ca3d0d2a27eccbb902134de0964c0d5109acb26bfc2f29b0b2866129451f9331147a290c50689752f4e5e3c49284732d9d5e9e19084a508ea5d6c7e389fd0d2a1d5ca605affb61650cc5219aff141a1294c275affacb250cc2529b0b14866bfcbd39109141a468a884ca0b140e28e451f88eb0d2a27ecb5f9109233e4a64c2392091e0e5bbca63510993f628fc51c88eb15b6282c5039109147a3edcd448a3f14721ce451e962b2d7e3f8456d88eb2f562494a2f9b17325a13f480257ab93f628f421b97ab295628f451c8a3f2d7e3edc4fd903d0f225d8cb8d87a5247a17e4c32872d30dd6a265209a890f96240c3d6989f1f7a1bbc2d985b127ba4872a63caf509fa4bda802d005298d5eae34a86ef0ade0174bd554ab94725afc34a8a3f11d62b6c5058a0722121ce4a558f992412177cc9b85f92f1e1c7435f944ab08f5afc34a8a3f233e3c1c94c96ef308d5e9ea1984a53616290c50683c330256bfed85943314862b6c5068a39147e23acb2c8739094a4cc451e832135fe29043e597a7295611ccd235affb61650cc5218a0d302e5964d859433148628342529aff15b6393c5058a07297a249423996cea97b28fc9988a3d0eae52f4bda85fb1ac64f54c01977921b6290c190970b27ca4744631919f213231447938a3911d64424916978b1c6a37247138de90e7268ac1d5939132e26cc4d97998b3032449404689fd241d68aed1591d31b6a4784a6d996b30ba35ec3e5899b29565722d15d331147a1d5ca5e8a43147223ac884919f0e721594d1589e10f2a58fc98690bf1f3263d44ab87e32456620c81e901106fe4004b359aeea41f5924b0b5b038bf6266c3345763886e5d8a884d10914716c2eb2c8a3f36166c0c90792d52fed483ed8192d52cb228e4c3d8a3b0e926c0ca199b0b137e129451f920f2f16262c2f38791147a551c0608a4311d65a64db5949920796c0ea199b0b13821294b2c8a3f14726c0c99690f5137626fc4e189b7094a61ec51d87490a0e17847ec83bd23d543d6520987b21ea5e2c51e532db60650ccd8589bb137e4cb451f965936166c0cbfb9845147e50cc2528a391ede5964d859b032fee0ef43768f7b1eee26ec4e189b70e92141c2f086c70ab2290c91c848108fa42f4810937304b215d485b976d244646d41178227080e5524ab694d720a23f92c22d84514754cb652091ed31cd47ae91197db23d645649968259302a28f27ecca3b2f1e262c7ec5b03947e6c0c7d18a410f96290a7d1ca3f14723e8cd81923d286612941de95531476141cb2c8749361626fca578a3d226228e47b78a4322ee4822a63d765298d6c0eb2c8a39147e290c475987b1476141c3a49177360629047d183bd28666c2c4dd89bf138612949bc8a3f1472141cb2c874928661294a7380c12eca6dfa9bcca3d26f2648488891a529f24bdc28c8feb1de643aad81d65930f628fc51c8a3b1f466c0ca198a3f094a28e47b783bd2cb2539c963922301825f6cbfe94c6b6075e2c51e54c7a98e40f27d1d433361626fc4e189b72cb228fc51c8fa330f628ec3a485071316179cd818a43265a58ec4678f9f2d313e8ea199b0b137e270c4db9659147e28e4c3d8a3b0e92141c4c585e73606290c996963b1f46691287ad4e701824cd2d85d433094a6c2c1de99e0b617596451c8a3f148623acc3d8a3b0e926c2ca1984a51316179cc8a969936d6129487a848906422494bad949ab6176c2ca1984a5309d6c2e66d8d6327aa61ec62798492ef2436c8689659361666548e98a3f147228ec283874928661294713978b1316179c51e8c65265a3c9c7278a4311d6539c12a8de9018202fc05e94b136d65a649218db5293261848f09005207a5be4d379971303668bc82d94fb064267f46de845927f25c0c23a972728c65aecad15aff8786604aa19d659147e28e4a198a4135fe290c47587cb228e4b0c39c86a126625d0c51e52c3b5fe28e4a198a4130f628ec2518a3f0a0e59643a492c314861f2c475978b131628f412a96a1236a26f48c2914ca58750cc5208a3f14725964c3d92c30946290c3e5848504aa5a84192847325a54b0ebc58a3ca90715bc37796c4a91f09649dd51859476) (ReplayFast.packedGroup 6 0x28f43ab85fb1336682cd3d87a9287146e651e85fb32060c842398a43286647b49488fd134c2290415483ab30f20f341e792432e0a0164bb691b91e36507c89f822f04ae0b3c1658305364161e652083ab28660aa494891ed064211cc231998d360a1204bb6979b045e089cbea8961227e422490f805930f2458481b8f6504b26d948875a619fa24a4451e85fb320628e44cd969334161ea4d308a3d0bf6682c3d491ef14726d047fb859110f2140428c93bb2e121d743aa94a121464ddc5029862b4c3605cba080bf34c246e4c75825933ae4eecc948829230558b61e19433055261ec20b85fb08a258b41fe9089215d3db651e8a3b30f617ecc818a4313363db449283c312c21ea4a1c9a71147661ec51e899b078617ec49289610f5250e4844875706421144b17836b346e0ebca0e9119347569c6c0b9a3729b93db651e899b320611cca1996af2f7e6934b678f6d0552247c5069a7128fa460c43c93eaaba350ccae88a41055259dcbc298671f660a34ca992bcaf0b59dcae88a391486239c51e85fb08e60c84c8197850b2e503c39f87570c2e605cd8a96cf2e2624949cd92d12d3a1584c8996eaa73757449cd5785b2060c842fd8a41075650cc154929123da3f449cd92d1084e10ccbec90892f0a0f341e792432e0a5db402c8f1b045e44fc82f959d08fa4e72bc2d1ed0bf6640c9cd92d12fb242245208433084e0c847e883ab28660aa4cc6976d244608bc11397d52f0a61fc075913ea7374a449cd83cd304d4e6e9488a4128666c14c13571394721404b89939ab04f50cc52082a9257e0ff49a6c3cf24865c1402c934d05a25a6ac12ca3b2866612c52056779476574452094332cee28eca1995d1148260941e79827318a43b2c13d82714865744c128a41147661ec51e995d0c42187cd25987b28666314c2c8341343d657651d987b304e5744c128a4125a228f43ab85fb2866105c1d582a9333e4e2ccae91f3318a08ac9219783329240ea8f9ca3b0082067c9cc5825aba2290451d97c32865609e51d94332ba2612c5205035a866105ca5155d194865744a078a390b2e40d44739433304e1cfc19092912e0e490cc128057055e47ccb4b58259472239ca278597304e0f341e790b12e6a515cb8299c1124a67e4a1992c904aa503cc1292d113362becc3b89252866639cd5789fd30d2117415781cd343d61de81e987708ea5d244fe97b121064b7402b94e92ea56096b8c9457044e08bca1998fd31d640f44fe89f713d260942f19aaf08ba5fb44c48983039a293cb41905121fe514ab9aca390e7e1404b9a921328e5609e12a94331476105cc13822b2b2e02f492195ed25ae4afaae8d0351486513c51c88e7286661ecab28a3b018202fc05e991f2eda5c24921822f25924afc9688429086a11cc190970720be118c7e89935271e57441d28a09140a51ecb2091f13366222484493b51e7a0dca7fbca392d2617ec4f88ff6a06b28f44cd85fb1486513c51c88e7206a165ca1c8757288a5a4ccfc873f0c2e52b485f9b7d2e2a425c5038a0b275a484ca3d95450c5a18ac3c987a3129a6584ccc544594760c848f68fd1288940d6521987b147611cc1909291320647b47e8944f14725c2481a8a3d2b3e1e8cb49935b31ce5ab4b1d9741230602fc414948f237168dea198a3b082e28f43ab899b0bf6537cd28947d27324104d1b5445947a1d5c521944f133650e4a1998fd288a460cc2597c3318a0bc4c539243208265e4a3e9892a88b28e42cb8a3d289e239c2b28739233e51147cc9b7d207a21acbae4fd1924a247ca5c563b93c21d242f399292c754d6e51e899b31fa17ecaa2969d2b92515cb9685e32f664d6c8c186cb10523f4281aca3d133628e4280903534c2534406092dab183290421b943305520c8480a807b2486016cb4d82c9318161fea19841330fe495ab9cc32108e650cc52082a9086e610cd99960d06020a1c13c807b2d36016cb9c5af9ac066dc4d9957bf864211cc51e9433349a5efc22c96af35f2247cd38553b885250cca9d8fb8a44b53bcaa558d3b11a4fc2bbad8db2a953c8643c9b7cb03f54cc86c9965303e678a989c22b26256686b6599a09dd341c4cd056cbb3224d3ac5dd31d269d5ddebbb98bb2d963ba479082b9057e106cd904ee9a6263ba415d82c12ee95fc608c935ca77f48ec8d0d1a1277e6532c81c9fd13e24672884d4ef2e064bbc8845aa7a5a26a9ac93c905324d437e0e080bd04315f7652089032fb94276128909caa1331945e78c4f1e4e542451e4eff9af2290477f90df320654cac6cda5331b16766cec97f131a55bd6b7a903cb14735e4c515495a92a4892ae6d5cd2a35440e881867b345944266da9964ac6f4744cec506b94765514835903caa975c9c83293ff280e552c81851e7adca479aaa5d88d27e24f427b8c32136295c8e1cb823d2e453db67b68f712a9566469ea999130054c769c3931d2c6d454e7249152b51b3924d4653d39c8e4f4ab88ce4722a54fc67239a8ca7eb38ac71b54079c9e501a951ce4f2545634ec6993f4a1bf437c9f84effb1a64fc29f9d0df27e56766c6993f2b31366246df5b29b65228e2b51c6952d4554e60d19538a5632b049584f5b893e3d6aac1c4a32b0562ae21798aab6571a94d9550139eda404ab6bd3bd18ca576cb6b99d91479562e9f19400b3b36764ac590d6a2cf))))) (q (q (q (ReplayFast.packedGroup 6 0x2f44cd455c9894e5c1abdad7b51fa6266c9dd8519207a57243c887a3124a5e8493e959e9fa7318c9ec93e523a229046bd93ed317e552ca77996b30ba06bccef942b1fa6544297ed2fd2a954f7e25381af332a336cc2b990325313e2e63193d927ca28f412c87572aaa336ca889995305248927e9d57124865c1a90bdb53235228fabafd75f242d48968e99224acbb1bb411691c8b29f37248e8994ea9c729044cd85fb13fa1f2c8ab890306d20d8ca41957b29c6487cb2e82591fa558c61b4836300b258c27f1d75f1fc63e2aa88d38718c628f451d8c4f260a6894ca55a07b40e54449ef50cd8be225d433590cca577068c7b695392ee168261159a092575452e7b6948d0c32444a897ca411eda4ebc80e912f22954e3651e8f752a8a4e32a66d4cd32e94896c5f95b524495ece4ba97b2a99b28ec28094cca94728e42809433055e015ca5191210d225352d1acf6d1482240c3d69a11346a542a96fc3bd2e515dc6115976ca3432f3c51c982923425dc496f54a18eaa528288dc75d223560be47f869b244253cc3aa95b0ae8b1ce4ba255d1a45a39127b6c4a328663db452095d1305e06bc7b68a412ba20ef451e8a39309e290c89c97330bf627c448f9878a27328eca1982a9077a42127b6d4332ba20ef45218f6d22726d54d9695d1148644e47b6984f13e2503cc9a8a3911ce0ef4a1991b535f6596485182af055a282450289bf36025c24c9185fd28f647bad96db2d35f56d56a1981b503666d5289ccf6d2ba2290c0d7984f147228f4b998471064244e4d304f6da86657447b681b503666d527b6cf6d2ba228ec0999433081e63441de9b1108e2613cd60832104fa5c8cdaf91392876247caab987d13fa12044b4953b249e17f49a55ac1b58228ea7b6c1af1ed96b0651c9ac130f557460d795d0a46b60a491a93bea62741d498955d1948650ccae8847333426c5cc21943335f20f3cd5c929121fd6ae6cd09af9079a0f3c95e8a43362e28e439f85972ba26ae4b9058439482619c15483ab086e0a34143984336663b5cdb892bd2c86417c8ce835531820ff2b21ca39148201741d5943305525b3cb9982552c85417e51c943314820aa4b9982552c355c868ce848106425c642399433252267047a39741045e089cb9080572d2e417c1d28391202a0d3404282cb2fe26cead5cd43314860f341e792bd14723d1c2cb825535725ccc228873f33f22494c81832108e64a44b8299c124863b7c1178227207e015cb4b989922824a24bde8435139e417c80a9655010a5b04b9b5af9b62e6684ae88a43365a574423996cf123e0c84cc684632d5e6c5ccd09903148650ccd7c9ab907f6570ca2698e70bfa574423996cf3342290cd8b9af9286628e495f84371af20c84cc683fb0826118c2408409337a2f3cc4b8c4f309269346589331193a533cb998c651e4e0954cfc93d52ef254acd6996af1c6a47446da922d1c4e37246f48ee5365e5dc4cb79ac533d6562cd2195911dfe636c9fc972727fe62349f8971121b2678c722952523be3734c518be5278d3b96a19832108e63b9480a8085250a3fe4b3295f72c055136bec91ef2112513412a8481064250cc78c8057017e5a5c16b82d532fe5dba78cc96f12e250cc2098a0d14723c64827999b29424464d8c9220b65b50cc15782ad155611ccb679b2d14721aac95f9ab933f2247cd2696af32060c8494890ff36e24dfc82385fd36e211ccb678a3904aa5ccc190998d28664d7c7728225202a446404283af250a3fe4b328051306e45ac0c98fb8a08f47bcc4c90472b5e50747d6875129424a12c4cd4332c1a59940429284a6ff0e5c117937eb65b11cc190846309026634a199b0136e2647cbb6822f35fa10a47dc905f074a0e44c1b9b2d36654d7ea1985fd0bf64d7c7729898a50b283451c859721464a348a058e78bfa574423996cf3342290cd8b9af9286628e495f84371af20fec2098409312e313cc249a4d19624cc464e94cf04aa5ccc9ea97792a566b4cc8196af123e639c1908463090238d4cc691d11b6a48b47138dc91d8e6dc478c92851dca3d9c80a929735b6677c6b2958b30ba62fccb598db27f64ffc6279849299e47449168e271b9237a4b93988d17ca4fc4a84971133d6607ad7cc4730642118c240998d2866559405f991f2eda08bc78c840508526be47dc4f19864211cca19840924ae6be682f83a5072260dcd969af8b12f625ca195b1794766684d8b83cd079e42c29a5d43326963c64892943cb62f668451d987b266250ccae8832108e6118c2409b17055a28ecb91832108e642c4115812b2eed6c5e51d9897286544961c89b2ca49f28ecc3d85fb1472290c2cb9433082e49ac1908473141a58bc115924f2cca6ccc892944134164224b2a961708a26c5cd7359a1aba2640c1908473148628e451e85fb334246e4b998617302e4674d8a96cf09022494d3d8a41075650cc15496cf124a5c64c2c92912e820164a0f913f059e0b4c16583032faa69a4b8b59a1979e318ccd096cb147a17ecc0195d1320647441908db5245a389c6e4943314763144c3d97231e4e3db45208d7b05525efc49283c31c6a37a4b169817233a5c64658952b0902609496884272f2a67eccde89772fde6554871994b33be4f8cc9798bf27f24ffca0390d927a24fc4c46972729de5644cf58be5278160967b69824b4f7) (ReplayFast.packedGroup 6 0x15bcc4496f4a08b434c51e8a41298662cc98a90450eae1cb4a40921f2d4a5eda822d4c33166404c19084a321a628f4520899b14861a543ab904521a628f4c5987570d2a530c80983210946290405a8399148608cc02184172c0a5174a4895c524c6661ca6090d3147a17ec251899b12421ea4bc39818a9836df4a6083af1f5248f43e592e49f53105c99c8fa928b646cc95686ef28ca3c24d1f54c1a1a628f4520899b0bf662cc3ab9a5129860e6411980b50086517420b869520260c8452194c1301a404c19084a3016a0abc1569243319a41e495f825727263cfcc3954c1a10a4b944929243298263f4d4d99c8a08b28ec9dd9491243e597cb5290450f52490c83c9392a76728ec62793b2a62b128c05a81bb045a4c52cf0c3bd33c13e3e51e85fb1f1d6ab62f38737147a185c4f08757355a5ecc84a90f907f1425651e903d2a8a4252d20ca3d0eae3eec2fd89fb14820aa4be19a5f124a5f64d209a56a0270704a15546980f2417407680e6ab6f0e04adb58b38946603a9e0cbe52aee4f02a36d3d1245a4fc2d1fd0ff25c9678625199e1347e5ca297bd0752b894aced1293bea987530c9598a4325ee1a6cd5e5aabb55628eaa61d4c328da4accc5992f7147e434c51e986d148658ac8cf965f28d228ec80986170e6e262cb5498532dda6a5cc79930929226214be78643220963ce51d9013352e1cdcc2986470e61530e8698a3d147e4bdc95998b32986290c25198f2a98727ec34a92990bf6290cc9399f50eae68c4b159469233e51f49048f072cbe67bc96594c30d761ae446f96a333061e444c097a0b167128cc0752b3a56661b419092b3094606ec24498b325aa28fc8698a3d1476179c4c597a1302e470486793a52026505c3ef87f131c9433e95984a3045a433aa36c3c31f194ace95989f121a628f42fd869b28da08cc97b8a3f1486128c05a9a192b62675c8c096052a9a128c4f89a7f123e2754b14980710f221dc904914128fa67bca6186b933a1553652093af123e58a4c038f20a3031a6c8698a3d094608cc05a9a19230202642fd89f133ae56c4aa69833064228fcbb681bf0382114c4ea891f1392651c52087cb1336446c93d94652a0e4d9c45d898731bd4ace8698a3d256651b42518a3f14864884ab897b6a4432904a609818af6f02d425197b6a983266c3e594690bf61a543ab89fd369a4a64ceb94c10f461bc4375903d28ca48844b79384af6f5c1c04181af343d4acea3684a3064206bc95980b7017211ccba0546d8946434c51e92f7147651b47a0946d0d3628ec97b8a3f1486434c51e91c10bf627c42f3898b13aa247c4e4887910ee4504bdb94d109fe4cbc05a866f22ca675c12c912aa8db434c6f48be52aee28f451d930518c6313caee946d196228fcbc58bd11e4e652c97893c133d64d3ca959a9d0946358c9ec93e523a2372491684731ee238d4da98e272352489297bd2f732ee61b451d555588e606bcd14554b9c6a48b4aa5550794821f2c34d823321a628f42fd899b016a541caaa9a192cba472412b974d33ae1bc4b77809928ca3c3c829982eb2ef4bdc51d84a7148665dc5068233035e5db2cbbd1ed32ee129c86992b125ee28ec2539707079a0f3c0d79af4a5632904958872d34f627f4c0c52b1a5ee28ec25381af256602e49589706b2ef24942539706a44b36d49124f8fa9be3e3ac92c56f29065d34c9257b793165edca6884ff32755edebdb9038a5ef434c51e92f70cd665da97bca4325ee283490b84a72b494bdec0b9216addb5aa4b768f06b5571414d555217a42e4bdc52190d3147a283434d86ef094e02d4c1052f79486485c51f90d3147a4bdc2828a0d094e02d40d795aab043608489552f7a42e290c51f898b161227548698a3d2f824bdc4f9869b141228142f3903d0f223ff490b8a4313aa434c51e92f70bce28fc81e89f3131626fc7f18ffe9ffb3ff44a692af12fe403427f95730ae25b1445188fd29e54bde52192f7242d3f8e51f903d0f22129c4df8fe312b2290480590030f96553c45e9190a5ef27545068a3f1316179c25390d3147a247c8b2850525ee45447f190d3147a28fc28289f10bf6247c34d898b016a56ac0e081bf221a02d4ab783bd0642434c51e94bb261e0eacab1901f240252ccb1e821d086661cc4b0510d94821f2c886894523dd45468a897692ca24a04a7180b52b554a06940832113e2434c51e85fb123e1a6c05a83ab2b5607040df844f08a6115483c95c1261e0164968969512c253f4bc691e523014bde51f8a410f964444a3288bd25ed61ce8449872a42f485c2538a3f148664a48698a3f1316129c51e80b523563de4282983b035e56aa8d5ca3f207a1e448d5898b0bce129c84897a1124a11d40d796ceb25315bc7be8f7521a628f42fd962b13f65a8cba69483016a55540d89929205649c2ad5d2b32b56558aa71c42f078607040df95c0a357290c2539217147e63ce8698a3d016a0ef4ab799e131e646ac190953d036207040df848129c65d7c98794b32c61485e5f292171b6a6d4c6e48de923da434c51e85fb245a318cc5d93872a560c848e88e2725e232c451f898b0bce4c142538d631c6a3e2cbda90d31ac632c497891d118c662ec9c3952b245a28f49ec93e5147e1bbc9ef91d3244a62fc97e90d32aee4bc46588c63147a57241e683cf361255c4627978b2a22)) (q (ReplayFast.packedGroup 6 0x28ecb8495bc9e3b3c747a28f5514996a567638ecb09466a5285cd4c331494a26b99825525115e2605a821aa22b432451e8c63260a4aca9aec3770726020c51f87cb045a02d408583a526ba66fc88a884920de23acbc459bf82160e4c0735111aa865434cac91110a0a19bccdf5849b092533ca618c9ca4db3db44fd87ad1472165ca1988730d5215c498d926d21713bde7b68a410f5a50cc77b9035346a5cb2baacf6d10e227bc51c97550ae20214451837f0691629652184a3314a61ecc5281af33de3db4a6596bf2b2e09448cf56bf835e62947b694cb04aa565ac52c4a3314a5afca9b8a3cb22b645451c56bf9472165c060908ab14b128cc529537b3de29047b68fbb078654dac52d433147a4b24c5299ef14823db451c96bf2aca4ebc80e912f20724b448218fb6aacb5c1c1e683cf25793ede95f83cd2579629625181af1eda532c51e99ef148250ccc528255044a073c7db8edd2aca46727dbca3d33de29047b68903147250cc51d92c91f6e09543d696bf33f2527c95097531ebe2494437944f293a51dcc2f95cb288e40f4a519242aacb0d6c80a549fb3de290451c8f6d2d7e28eccfc988b12061eb4a198fb7293e4afacf7d9ef30f6290cab284a31eda5354d2685fb13f61bbc2b786e12e9a1a6c97c9706a9ab53548ef52f9b3de128c1e683cf25f16936cf784a3349a453e251914ea9ab28eca198a390e92559425182a91eda56f4337861529aa480cc4a89fb2d7e452cc5551dfaaca28ec2518f6d28ae477c4fd97b3207a1e94ce99706a3bf515cab284a323be50cc1548f6d13de247c4ea9abd29521adca7290cd364d559651e843733de128ca1982a904aa559486f80bf24860fe2cf7ca43094667bc7b68f751ef63df4b518f6d299667bc8249433055228f421b9b7332a652bc1e683fd1e8e5b3484385fd2afe50cc209847328ea089c0e79249205a5c9489a964eaaff27ecabf59ef894667ba8c4d96b32ca4622cf7d9ef28663efc20b8a390b2e477c1548f6d3056673495d8fbeb39b6734cfa85fb13f61a543ab97450dca6254a4687ab277167be7df9433251628f27dfc4a323be28ec7df861714721ce42cb99ee9f7f28ec2f38a3d1f7e0f0c4928a3d00ba28ec51c87391eda27ecb9582552da24654b8d94ccac9f0b5416b964f20753efea1982a9295d477e8ef987b23be50cc94584a730560aa47b687290e5a1c8cbf59a5f25762494d2b51df9486129ca1982a923be28f4a5783cd086e0ff451d8a3932a63efc3a48a3d035e129ca1982a914725b3402e9705257a67042fe872d039e5794d9c96972e4a43a4af192492e8e27f4a5251df94723efc51d85e70e92129ca1991df2fb64564d9c981913fa578c05f941eb03306bc2538f6d286660641e683cf2e0a507c92192492a8202642fd99cd361560662539706a3bf3efc8ef84a7315627f4c0c58aba8660aa4a728a3914761d247b683fb07fa4b44c55915b147610dc1e783cd2e0a4b44c0b8f6d0bf63e3cc92515bb64e56f430a86190bf65afc8ad4fbf894e50cc1548a0d1f7e477c4db89c11386281493c8a3b2f66129ca1982a929ca28ec8e08a3913863db44f785e723be1d24a418a0d094e50cc154924922dd520ea4185fb2d7e5c6c8a5927e9f7f28f4ca994af079a4af2d93db271ed949e651d91c11eda27bc2f38a390e9250ccbed94a922b225bc4b884fb0a02515c93c87071f7e3ec48839b2b23f545be1fd916f017e490a8efc4a7124a26fcb8356df9c4e35e4b6f94ef2e4e54cccb28dcd23be4f84ae9940728da43628c4d6372e0646229d9cc63276628f2a92d2bf07fa0abc92159abb3565494a759152b24f282cc93519f947a467c520899b0bf61d5c34a94092af65f7448199f50f5a27ecb5d96a92072622ca859477237946269fc972727fe6234a039188a54766ac95159e39486240c430922aa5474fc4a9292a333c5454e9f8915333c73914cf190d8a3134fc49e890d9a1b2129c8c454e1a9c228faa61d4c321a628f452199e1208a28347a08a3b082e4bdc1199987008627c4790985907325814afd873933de18848a093ea9e4367848228a43141a530c8698a3d1e8228ec20b92f713e2290450693eb275e3c8297bd04533c2530c8698a3d23824bdc87e54d58a025352afdd341055257ec9a94f599eb24fd4a019a8d254640c4ae899e2a08b128cc0758b3aeae444acf0d9e13166530c82284a3078602d41cc95e71ee2604ca9e94d9007211ac1048083084a10b4af580e6a08b678425194c3055e579acf0d9e1208a493484e4f8f947a185c34a87572f663e3ab52c0592d495ca625183bd2e5142760dd832121396786cf094c3208a62cc8698a3d339a15bc4fd85fb0eae68c415488a120264c5451d97d90c2e1cdc84a92d13112674ca6c59e1a08a0c8480999e103764272cf0d8b32986411480993151476434c51e8617260a313ccf0922d1c4e128c5f28c6331760c84b8591d11b920aa49798e35225237a465892f10eae5444cef992f147a17ec80983210946266c9dd999f10525a94da69243360a6432c97cd7b325e6df49689aad1b6a3f4cc5f8d652a965e2cc6d8bd12b224f04cf5509d89124274b615b7da1a628f42fd999f2d4a5eda98ac4a32f8655c49215045b166434c51e919f21a6290cc599045262a55ee5208903147a266cd1899f5339a17ecabd988b36fa) (q (ReplayFast.packedGroup 6 0x460c15493ef124a5faa9f7d7e718f231dca978a3d314a460c7b689fb0bf6129ca1982a934be06849f796572b4210ccaac99552e4660e2bf3d7e7147a4c1451d95b71eda62948c181af094668244fd980cab6f56dcbf997b6b21f02d4c8755b7835e56dc94e97e7147a4c1451d951d365e31dc93484a330f6412452184a32b0628fc47196051fe141262fd90492fce28f49828a3b30da61ec52194c3253a08aca8e9b3111c658149b1920b25323fccd115049947e105c02182a920e6697cb4e904907324b92934ca43253a128cadb97e7147a4c1451d94c3045631dc434886110d6219c19292690bf657e4bf38a3d091217ec9828a3b34120964adb93ef18f231dccdc951d36623b6497099d72e3211b4b6783cd079e57f4b72903f33d95c66d04825909120a1cb8c94c3045651fc9c783812c2e026436f8ff3344557e6afc99552ab625cca108925079e1124bca930f1df6055c1fe5269a3b228f49829719147668249f78c7918ee66e4d9791bf2e9224941e683cf08da57f4a3f926928fa69ecc00828724ca3bbc07b913cb0034c1451d95f932aa60044b99648ab6f27c4bf38a3d260a28ec25189fd2ae2578a934cc7918ee66e49828a3b27de51fcd979b3104a649a4adb97d0a53b5f9c51e930514764a747b698a5230606bc2519a0913f660369828a3b28660aa483984a334be560cc068f6d27de31e463b99b92a025474d979b27209257e487285fb2fb260f484487ad12ee65ec7ab8433263d60e6bec9795211225dccbd5073924a421294ec3210106530cbf38a3d260a28ec11593ef18f231dc33e99b90d066cbcd9881af2af211ccd11929d14860e641ce83931ff228fc2519073298606bc1159a23016a290cb1584a31fa211cc0d79839218a581478e92cb243211743e89667246e5f14b4889cf220d41ce839938f08ba118cd6592451d8a61c477a83ab1e4949161e69245245e490cd4f9144a53b11cc041929d06923ccc77e95f8ae733ccc94e57e7a1a65f9a8fcc47306420d22b58c1ab094611cc1e7832108b15f9ebf39b2f366250cc7b696b1064a290c43888732842128c0d7847323f20f3c492921913fa2254b32960d2e720d9c965808100f6622cbdb9ab72c4d5ac6b5884a314863db4a198a392fce54bc51d93052b1e3c2c48187ad2d664b248fc90a321424d64bdb96cd295e20842fe892512c26954c1e4f0b948252bca978a3b260a5b347859b2f2fce5ce2b58ca431eda50cc51c923d05525ac4b595359835e02f4194944726b25f5abf3d52f14764c14bf38c7918ee69bc8698a3928663db425181af1486239c43091b5246e4b2c8518255075e48f4b0d91cb209263729e7c0b72f6d51fe1d1947ea6e329041d59370a673185c10d5b77b4863eec6bd50b19d923b3485892431d9e129cdbb50b1941a61ead2ccec51d9a696280ed03f203a5d02bdbca431482128cc388a3928663db4cc689030f5a06bc8da89fb2f6e24941e683cf248642c495e903f147667e4b5496f126724f3c9a38a0d1ff24674239832106b649b4b39834caf6f3db44fd84a3331a290c51c81af236a29043d6890328666d44bdb97550faa1f4c9649a110bf2622c2b8917911455d5652084a328666634bdb8a431eda6d4451c81af236a1eb448193cf268e3fe4239970723da0c84baa912eade3240cb78988b32125a9c2b8808511460dfc80a51798ae2290cda8970706fe5d5c8bc931b20295ede96892beb0e308b40d780b50946086ca61977d337e61c40b1906f20ea08b4cff808308e6434c51e80b51482290cbdb8a0d2e5e5edcc3899bf148200e4921942521a628f430b81af016a128cbd786ab2d5e699ab97ca3f0f96262c8ac972f0e7e1c5c19092ff1dce47a496257b7af6e530cbbe99bf30e2058c837907521a628f42518a410072509451f861708e606bc4c59aab22b21c4419094b8b0e3530cbbe907508e666fc8698a3d035e128c5208a4330e228fc3e593551ff26a8c30b935725065a4ca87873f06426354c3697332dca52e29abd4c321a628f4cdf9aa30c2e290c9aa8ff9148261c451f92d91ac608b4cff8083193a318c8388ee9016a55dc2518d791bd22f449ab9803020e043487b941b2d7a4f949f694251962686488894cf33be2f94c2e98ff33d654ccb7b963722e65c1c1e183bd1c6a3eec7139774a97352e4aaa845d124a27f4a6e51739486283435591732882699ad51c1af045a02d4251821aa6ab66fcc388a3f1316020c11680b51482290c9aa9aa3250e5944190929cb0e3530c04180b5045a67fc239839901ce041c87b827930e166fecdf8a3b298661ecb02822d33fe11cc25181af016a565c12b90d3147a61b43ab99a71482290ca2e8a3f0f9652fc190955529726cdc22e974126ba24944fe80372482513c4cd85fb28726974d28967eb37f28eca619579045a67fcbbe847309462904cdf8037007a0584921903707f63c8c83959bf9476530cc3d81af045a688c04184a3016a565c12b986d334e434ccdf8a3d0eae28ec0d784a323da0c844cd85fb1fa2640cd3d8725253269741039a513345517604184731476010c1cc945d1f6a525cc38598db14a460ac6ed9cf06126372d9bd719366e6632aa2d4572a8a40f42f890c0a3f306bc51c91b514855786a2b8a3b364e5e54af0977e9f973f2c8fc4f4591321b7a925d04d2495495e92b9a94ab7b) (ReplayFast.packedGroup 6 0x8ec7678083073255e4c7b59e3b3c66634a1982a936ea128c9018fbab3c7678c25191b52f6e3b147658ecd36016dd651e91b533c628f425197b71d963b3495e51b59486240c51c84a333c606bc8da88e710c26dd4ca994af079a4af2cf1d9e3331a28f42518fbb305650cacf1ca391486239ccf1923d094647fca1984a336e628e452188e733c648f42518edd323a3bdcaf8988aa703290c48192cb27026d0c32b9a0aa9db06d4a7680b100f611ccb9c93a8a80f36d48c458d3a7fe634ca035875aa865434c3a5789845a5e22b9ad73514756cce2399b32aa0b02dc76695049d9f3b247679024b4b33b2cd2c54c3845a530ccff53d3a7a64f42a03d40727a15bc691e9362b17b62f4b7852238786488c8f15469816251a28c1d2232305479e30b91e6b14b6294cc95455845a5152974d8a525d151bea378a38b4db6294d365255b14a4952b61c1af2d855ac691196b0aaab488caaa5109a212636a84dd8a521355606c5295809f1b0f0c9118f8cae0f488cb835421a4465082b9ec1af24465cf2a24c32924465122bbed4c32ef96286a0d98c3314143666279114a7a34f4486c50b998ca42e4b6a524998ca42e464e9070a987530cc5253d5b14a32749ea93fca7a3488c9e856dfa4465b7a8c4d2232311501e9119406a7a7488c9e94f71a4463dc2c0bd223302d6c569119b14a79b488c9e65749a4465d227e6d2231f995d9e9119766a617488c9855a29a44668a28ecd22323b16d4e9119b52ad87488cb615741a4465d02b67d2232d9d578e91195e2a37f488c8df50efa44643bab9cd73906914176ab892fb35623c0c82e5223a44649248699432a493488c924843709466c14bf9943524864afad82d249360a488c21b84a32ee23db452188711472492415497e70756488c02e84371f6667e4d0b928908ea0c84a058f6d148621c4d0b8475141a28e493696b8a817502c8fa9b32aee36bf495e57e7a492488c51d97e7217228ecd8292492fe655e4d5857e7a51650cad82d22324920f34d8290d32865463651f898b2319492694897b6a447488c51d9249094606bcbf381af244628ec1158a43337e688c2398a3d249227c42518321016a4a44bb8990f2c5e5edca079299359a0eac9089634afcf50cccc697e72ee158d6b1a989ca447488c8f69249147a5b2ca618473010606bcb86822d016a4a44bdb9045075611cc04189f10d564a64b1782052c6a57bc1909887273e40ea8f6d1ed14854d961cc8a3f1ff24d94b099236a3db47b4cdf96cb2efa41d404184732e1e08b40d79249147a17ec48f9615148227c4b8d88712f82128c05a97af26725aaca9094df0cde4b4487d85151f223c1c81c8a3f0f56595cc079647265e24f4d0b55218bf65484aa2856f22d1603e251980ead97488c6da8a3d24924c146318cb1094628e4a1998a5331a600cb6582a9245a32745218de92836533cb998cdb035e630ccca8ed111d635948e99771189e6decca695352b6a2f94cc99a5331b258dcb81972720ca45844cd9841334a47b471394291c6a66aa8b0d8a5193a318c5e796cb3006506c51e92491472290cb998cdb332a3b444758d651962533c0d784a32f82488ca198f6d2ee26decca695351b6a56d4c6191d3189e4c145f2999334a658dcc6c97031bd25c9c832891f0bf6663497989f123da5854b8d8969318e35eccd29293285245843ae94a0a2c35aac8b091130a2a4f5c8ba4ed1947a28e452181af123e17eccc68f6d28665f044f884a323da4a44b0a971b2e123b442518a39147a49245219733035e6634b8491ed2ee23db4438891f0bf627c435896ab0b225e8ca6c864f2b7a5782768d79b22263b4430c84fb271a5d94b4e579b85524b44bcd83fd079a4d32a6cd249147a3db42fd96ab0eba28e4521859110e21ac4bd181af0946247ccc6943313e253644b4969f0a025c249bb9231140a262499154d985520f0c21794d8a2eb38d4c6391751eb1488e9118a3d322241144c5879523da247c2fd8a43035e274cc9a97c113e2128c51c8f6d350e5d5cb8d8f0724121864bb89aff20d564466319223148666fc64e8ee920e247b448f922d249228f42fd8e351bd206bc66d97c1260a27c465884a3147e3594868991114722f3c7b6998d11ce600c97796152e364bcc154941b1af64fb4cca985d17ca62c4bb89a6d07564ecc9f98c4f2a663eacc959989340e5c9c83293ff316635ec6318cb125a26104cb18e2721c6665c9e592a2b16725a476898b3318e461c30c938d09f66c9c5028a090ac2544a8c3ca43230e3b448e25911a446128cc07518d8a0a4632911d40f148564fe7968342a4934924bdb84a3327d5a6e872969ab37f530cc5257e78d5628f42518a4314723db4b9999f51476560cd204f8394761cfc7c15635820e58d28c1c9fd237e5fcc92153bd97ca55dc9de540b948210dca0553efa7de28f49828a3b23065f9c7628ec71d926ac4cdf56c793f65b1abf3d1832fe65f9c9f78a3d260a460ca618a3b18ee129ccdf92432446055cbbe53efa1a6460a812d0e920496b5e21b9ad6a307460c51d9305147a5f9c253943327de0aa421b83f925923db4c88805d2d9a17f4bd893ef230628eca19897712e65fbcc6457b1af6227ec7b657b1af625c6ca1f830131914fbe94897b6b223129c492891f257e10dcbdb8ec51d963b34c885183b14a50ccbf384a72a5e)))) (q (q (ReplayFast.packedGroup 6 0x48dc521834135b65f1cb195237a46e436c5219a151482479c7ee979324164374253982b2c56605ccfa947d13f617ec3ab9723075e0aa4b198a4105524b44219999f2fb261349995237b2e606c4a8c9632b70f290ccdf81a908e66b6cc629973207e07a4af1520bb02e290c86d9a151482479c945979324166474ac184a334813f7652188e321b621848f3922b0fca3f7450396e1370e48da7eeca4321b62184471922b0f9e479c3f39a1514823f74bcb8a390b2e439cc2a918f36e6455451d96b73592605ccfa9a40a4b3290c51c85970f2a238c92c990b26ee517c4459916b593482c52157979486238c86d8861245611cc0419797035e290ccdf90db10c2238c9158473359241d4c0b9b56af2f479c3f38a430fa21f94cdf8a3b213e185c8bf90752f2e56fa7eecfdd2f32436c521886111c648acc0b9b5794861f3c3e890db33ea17ec9059b56af33479c1cc8a43337e020c86d886111c648ac3e787d108e6685452082a920ea5e6452190db10c2238c91587d1302e45fabccca3b082e08ec021979924ce6b640ec99f531395ade52192332d6d3f767ee8a4321b62184471922b0f9e479c3f387dd0fca28e42cb99271f3e41d4ce7879512e22504d069102b39f673c5218a390b2e439c4309a1514821e5447197650ac268349d3870f24a6276449a89491fce5e8c80d96b71f82693ace7d9cf1ef25cd43409b47082e4cfa7cfd0db1486649c51c859721ce3f7443088e324561f448f387dd0fca1e547cf9a1d0ac225c48814f9f948628e42cb87cf23ce1f9c3e887dd11c6436c89b92530e1e3e7c85490f1339e15b47834fdda3ce3f743358fcf1fb619e47ea944b1476105c0219398a897290c86d91e710c228ec4719233246e48ac3f387d10fca1e5451c9a1d226e1c3c386981728956876445855b3439440e88199cf0cfe19ec8195155948628e48aa85970ab61cfcd5a85dd349d6a9e4c5861721b668545208a431f66479c154879511c645fc3ab85fb0fa26d7427f938b243e6a9c40056e194861d04b70517fa1b667d4c6253178e1e45628f3d1e72866129c98b917f23ce1c643968a3f1476262cbbf8729286608b486d94cb035e66fc23980832efa688c83a8f8322b241bcd94942d2fc24134b639502a2ff436c8f394330e461ca48bf8099035e290ccdf847301065e44bdb90b12c41479ea198a3f1486436ccdf91e71f9611ccabc81af2996128cb0290c504b255ac98490db23ce290ccdf9433010655aca6584a3218a5814abc823b147e0c944399b512aaa0f347dd85fb14826b9482e86a7241603b4d31937d25954c269848903148255c4874974123064104a8294ed0132592cb1587d1239d55aec369432b13b6274ab55ae5b37e55e4ab890e908e6417478180992e9227f4d724fcba3ce290ca1990db147e68545209571337e55e4874847311c621840d784a32c0a5df4a1097412b324b2c83a8925208217ec3e7920b29ed479e52190db23ce28fc7e59309120a605c3ab8a3b337e06bca198617045a5e6c4c584730106688c0ed9075244667e42fd89fb318a4824dae84ff36924b2c99787330e825184be786490e063d144b14fcb947e28ecbcd8a4321b61674c62d8c51485479e52190db23ce06bc90c51e7a866290c86d808308e60c9451f91e70b3a1f44965835b2cb5479e4fe90db148621bc51d98170eae5e6cb5491e7112e3f2ac62d9f91e0d5e6ea19942533ea436ab5bd6b730aa480a7f9d51d21b664747f99291124a436c4fd8fbb0bf6490cbcd903f318a5f64d588a3a9fe7128cb83551db31a5fccbdb5b31993a533ccb793bf198a331cd98951d1fe54f3e9e795b2a1b7436c8228f6ca1b7436c1e184732ecd586620b961921fe601286dd0db2e7a185c2fd87571eda06bcc2c84a32fe60eacc6d8083302e0c84b5897073206687c7e8930f079a5a94ac280592d2a28fc906906f13166aaca2b91590e22675a86dcf6d2fe65edac6dcf6d20ea5df2bcdc4a32f355cf6b9e9b531c4e37a4c6d93f918a25774cdf8c9d27fa436c7b68dc9148235e476e8db523a262fcd868a3f1ac64b649f693e532ae506ab9eca3b1eda0c8423997f32ae2490cb9e5b0d94763db4cdf95790642020c2398ecf07324e54d8692fb035e4ea2c6dcde931b65c9cda998d2b1b7636c7b68a3b064211ccbf9957124865cf2c6dca43337e327462895dd27fa3db451d823b0bf61d5c520899b1dba36d423998170642636c65895451482266c2fd87a9369a06bcba45545aa8a167431087d5320a146c8379b03292a3e6c9a08417147e416cc3a93b73092677aaa2d6e52a8a17ec30f8923267a41d4bbe5545a0724104bdb50d9b37e327466d987b21a64362959cc65263a28ec6288a3d18ca54bc9594f7f9efe178caa25ab18f56479ab10d6213561436686c8a3ab5af6b5c42189012e755a8e52097f336e9513ea27945f23cd41862399060b2033724c8094eea94f56d4a5351cfa0725b948e74f7b8eae17ec7bd856f2d461b7c3809228abe3020c1cc80e6b0b361649e74eddaf6e2904bf99b74a3ff389c9f093f127a5634e71a8e27245a634a884d6f722116c066da91d1294d3b36a67996eaad71d5cab54ecbaaf243a4a769036a8df3fe4475946eaa5328f42fd9528b2df67ac9f7996ea36b11cc0419738a9ff2f94abb94fead372904154969ab6eb678c7b658f78086) (ReplayFast.packedGroup 6 0x28ecc3d90db094654e2abbd57721a62f3c9828a3b2a5e2f9462890c9279a28fccdf8c9d277e5ebc84d90cb19625b8c12d930b2b9a051452080591e1a69e2abbd305035e28ec86d91e709460954acb57afa60a28ec9e68a3f21b63eec9458a40a60b4c145f293cd147e436c52184a32f5e55dc51c92e930f64aec91994cb324e4314cfa825513f617eccc69a6d2f86612cc159a41124a4b44ae398572f2a465cd8f52e9a60a5ebcabb8bcf337e11cc25181af17ca4f3451f90db193a313c97491e7299602fc05e911521366a14af197412f6e647c6588bf717ea120c23f90e9055210dc08c9256a5d366fc64e8be5279a4c14bd79577179e313c51c84a3147e436c4fd85fb25d2422cd83942f1f762904154972b295e6c8c492971b25265a3486b90cb32de605c65852e9a60a5ebcabb8c4f18c64ba4c0b8cb0aaef2f949e68a3f337e327411690d32aee436405a94250106530c1cc8c63270e32c4a6798f7189e4eccaeb99eb17a2331ca8695b9360e492ca2a58f7a79a28fc1cc80b5337e3b3c25181af2b2e63dc76580ef2ab95ebe25181af260a66fc64e97af1486436c25181af279a28fc4fd85fb2d262904154914f20e6560cc3d9a5f3412631cb8d87570b2e185c7d9873f2716095c31794272bd1453e5f28c4f229e32c49de8be5189e4324cdf8c9d229e32c4a6793cd147e5a4c52090db260a532c7d99b0718c64ecc97499eb045a656401f81072be14ef666d90d921355ebe51c8bd1045a434c05a97af277a4ce463197e929fe48ec627986d196265bca8695292d465edaa94c4a3279a28fc86d82a92b0627ec8399a5f2a515a4e5f290db1486678cb4990d9323a513a8a7d30b189e128c5f293cd147e66fc64e8a410552453c9e68a3f14823ecc7c68ff2a29f336c88a8437229e0fe2a13d9bf279a28fca13847335e154760d784a3279a28fc869951d2d4a5fcc92196cf08d20aa486d91d91f9a3d6c21790ef06a26a54ccd9662af13020c1909788a617436c7dd83c30352128c98551e7a996336abc4d3cd147e436c80a84732cfb0d6cba45a81a79a28fcc01928b35016bc651f82a90476010cd78967ca79b4f342519789286608b40d7821b2f1202d4a195789a79a61ec9e6978923ce3b2476381af09465e028f3d1e7094628e479393cd19b6290ccdf8c9d189e57749fe9a81283666541e190db27de5e247638ec91472128cbce93bf36ee38d41de8e272c5648b476297b725e640fc51d898b035e37a4cf390392bea35ecc5097092b7a5f6431397f917ca501c95e933732ce318c65898a4ae13436c5218a392c56679c1e18925094628ec51c8507148623ac4c581af21b65c24db591590bc627ecd934f279476262c0d785dd2fb15e76bce8f26af135e242518a3b1472141c4c581af1ef21774b8491589ef33de4bc484a321b6290cb158a3b1472141c475898b035e679c8f383c324864104a688f07241256f4a38970923766dac8b393b0a3cf128cb8357d99476141cb8491589ef3128c4929706af134f340d784a32f114f36c0b93cd21b63de451d8a43035e5f6447484731316185c8f387f3213e649c46f919313ce17ecc9d8f7522fe6d74882903d0ade1bfcd4557d98bf65f6423989fd06425d22becca43337e11cc7bc8f7514766b6c30b90db2fb21e94c428f79148611cc7ba90db2fb21e94a8c8adb20d6605c2398f791eea28ec4c590db22fe3dec3ab84ff20ea4c5cceb551994863de486d8a3b2a324b2c3e8981722fd621681e98851efe6b42835ca3b1316185c51c873f0a0e5d94835551994863de451d859d302e45fabecd3cd1ef228ecbec9b5d302e45fadaecf791476262c30b8a4308e66d7427f8649213d3de68f390db1ef25464b129792aa3354648f38a4105524212a8ccf791486479c91993cd21b658acc93892515820f3ca8c963d21fe58cc96898f10bee60f4d248085010628e447590dd0fce44dad24d9bf08e6692435390a8b1e3436c521963d248640fc783981733e944de89b98f124a558f6b1e90db158251248f3807b08e60ca41ad96609ef358f48f38f79079e455c15e82c32c71455e86d84a723ce58f423991570652512403d835b2cc1455e9e690db148658ac2538f79079e54648f39233082e490cb19803b25a2455c7bc84a723ce58cc9689243007640fc21b947ca2af29048ab87cb0f5a487cbc99a9111d64cd4cc6921913fa4e02a3ed3cd21b6290cb1584a71ef20f3ca8c892523ce48cc20b84730eae17ec4fd96e528fa5a9cdc3931329ed5a9e52199bf2d4e15c404286e903ee65caa3ed9f528fa695aa8cd1e7082e436c0d881a9036a67d487f87571f7617eca3e83fd2a3229027bcc4a723ce3de40da81b321fe671a7bcc4732d9d4f360d783c327993dd67ba8f78a13f28ec84f958d2b7d3de651d898b0c2e3de4d5598852b1b41d4ac6563dac7a482c51d8a4321b63f7447e8905075e68545039817354e27ec338866d2f9e44b4d8e91c334716856521920b1476436c7ee890523ce685452082a910c25f2452184a313165b84a12972914726454283873f2b324962be4d7c922fd58f6da9875721b6290ccdf8fdd241628ecd6d898b0c2e11cc3ca963d21b606c40d498e2ac7b077c0ee963d20ea5e8499589dd13b25f3a905d0db148666fc23991e7342a2904154979324164374253962b302e67d43ab85fb28fa)) (q (ReplayFast.packedGroup 6 0xde4bfa98d32dbe0eaca8b5739a1b642e47d9952d1eda0c8452199bf08e63e9413c8d6321a2020cb9c8ff92ca2605c65891d11b923b54b5e97f5209a3b6c6da9b531c4e49246328c9d1bd23c448c6968d276e6644cca94cf23a660a4c5f95b527f26404b93967523fe653ccb295331af2128cadd98d29e233ecca968f6d0642290ccdf84731f4a594413c80832e723fe451f898b21b642e46b190d1302e32c48e88dc91db25af4bfa904d1db636d4da98e272492319464e8de91af63c44c5f93f91f3a436c51e8a41086e48f4c674f9d9f3a5a34cc893b7299e6654c14985d2a666594884994f2e4e4f84a7593f127a556ee1e1847321b628f4add9a291e06672c9ba552d9db63b6486d8a3d2a5a50ccb4d952d1d8a28ec1908a432f6e240ccfc94331db63b547d9847324da622cb328fb32f6e67e452194331db63b54239922b2d524a34042960cad37290421b805d2d353b167d9952d286609e451c84732f6e3b14c5e931d1aca0c84bf195f3055a0b0c78194472e814c76cdf8c9d21b649246328be5263a630ca0d9995147a54b4a198417147262f494594011af23b145e796bd2fea41347d98db536a6389c6f4985d22e23ecca198edb1daa11cca97832900f65832a97d9bf193a436c9248c65263a506ccca8a3d28664a2c6bc985d31865004a9796bd2fea3ecc6da9b531c4e37a4921961921fe38d4a359189196254cca679542a2e345c4c029a111c6a17cc8c492932a665b5caed9235256557ce5218fb308e65edc51c832124da436c51e9433082e165c48195f336865f8cda588eb0f964a2c3d689fb22e20ff4d9f8ef726d26b5ccf887ef2ec9550ec149543234162f686d8a3d25162902762d43321b628f47628a432f6e436c51e9433055e105c8b887ad120640fc4fd8a391db63b547d9847306425994c029a110bf25aa4c5e922a9d8b4a2c520552d948666fc64e90db249231945f2931d28366654c618edb1daa54b4b5e97f51f6611cc6da97b736a6389c6f498171962533c76298a11206577c6bc9401272a55e4a1a8a3f1ac61f2cc2e90e9016651bc91583251f4a59448c4953330524acca709958a72b577cc0b8ec51f66020c5f28473272a5af4da98e271bd23ecccdf8c9d21b64924632931d3186506ccca94011b6a28ec65894cf189e689491a8d7934865fd46b19533231150d67d990db147a50d476755df9db63b54a9698171d8a6284aef99bf2ae255e487455df864228ec5218fb3010611ccbdb97391ff20e64aef8a3f10e6262c7d29651256e6312874cfb321d211ccbf99211206d628686d8a3d337e32749248c6517ca4c74a0d99952d7a5fd47d984731b6a6d4c7138de9148235ecc50843700ba64fc6b1985d32d66c049fc93ff234e55c4abc90e9359e672c159974920ba41f4a779727311a4fc49e951a7ad7a6d4c7138de91f665fd46da99bf193a436c9248c65263a506ccca8d6330ba32c4a678a3b189e689491a9533231164fe5208fb301063b6476d847321b628f41cc8279055264fc8d34ec59f66290c04184732f6e436c51e8e35078610c476289fb1c6a5aec52197b721b628f421883c31f66020c23997cb207e50d451f87cb2c565b9424283211ee23e941bc828b2e7259a425396511e6a577c965968526760f9444b98c536b228ec38d96fb240641ecbd657cbaf9638d2762ca4100ba0a24be58ec51d8e3b2415a95712b824974d6798cf20d228ec1d783251e6e67e49b28342a0f70fcc83d57cb9f6611ccbe5832124213ece7d98a4136ea436c8698a3c9f67436c51e8fb321a650ca7d9d7b721b628f47d9928b14755ede25197b7286669640d795b30172490cb8357b7a1b628f4bdb84a3055252bcca983cd25795edebdb832900f6290423981af279e5d247b69b7506b65982ae0c4a72b81480e01b803b28654f3e0d784a3279d436e86d9203362a4f6c86999e2a7b76c549ed9203279a28fc86d8a4130ce3ecc1b38361211602fc05e96c2b62b480c9e68a3f21b611cc1909b1524064f348078a3eb62b128cd8a8fbb1482619c21b836706ae51248df98c12a494f6e90193cd147e4f6c9ea900fa86a403cbc453db9476480c9e68a3f27b6434c90153dbb6ea4a2c52053d5b37e32749ea93db245a2f3c51c9203260a4f346b28a3f21b637a44fd85fb1dd229046bd92f3055210dc9459a812a6628ec627941b09465cac9f292c935fa0fe49f68e35124a0f34d7d971b257a389c7d99b073646501cb4692932a6a5daccef4ee9a79a28fc86d8fbb09464b22901d305279a359490190db302e3eec6bd9533337e32746318ee920e25474c01941b27ca2f94658925523a654d451f998d25e65bdccec8a391bd2529c6da92df1c4e4fe4c6997272e066624cd293ef1fe6336cc3d8c4f31494b7e9e68a3f0552128c96f54a7b31a66fc64e8c631dd24f346b290713006506c9f291d321b63eec6bd91d1147e4bcca535203a79a547451f998d0552128c90154a7a60a4f346b294a71bd24c149e68d652a666594ada97032e4e4194da998d2aa3b5fcca8e96a4b3b36764d8056a5a79a28fc52084a32d4a490cb83551d816a54747dd90da9d9f66fc76783991d954c165f2930518a243249e68a3f1476105c0d790db337e3274abb8c63344a54e4658958136623b3411d8043073255e483091e72b72406497284a32b2e51a487f5539a60a) (q (ReplayFast.packedGroup 4 0x40548fc8a3f1ff2457c91e8a4126e24d8cce582b5094e5d02c33d8671206622c9158ff923f25dbc041807b293a50ccb2f903928a2408c81f8f032039619e7b6974906ce49ac19097b71db667e4521847321b628f4520937130ce672c15a8a3f286650acba09adb2c56596c253965f2de15d262398321035e5d22935c3211eda11cc1ad81af2e91457e1908edb1eda290c23997b735b6596c8af4edb9db6436c51e926b1db2657c7d98ed91dae6ccacafd95f20753b6ea1990db21a628f2b3ed67d20293db67b690db21a628f291eca4321b628f491e87cb26e13b665218ed91db63b547d98473064246d4b329432a36b290c76c8ff91f6646d276cc3212f6e3b64cdf81af1eda479c52184a321b628f412a9597147667e47d9928b120611cc936988b24565aa4948901c9db3436c8698a3ca517436c51e90d3251648f452082871db6436c51e8a41086e3b64a1990e52f714a2e52090db147a290cbdb84371db23b6c7d984732516436c8698a3ca51750cc7b6928b21ca0aa451d9a0133f248acb5483252f724a347969b66b37f66fcc0b8cb1193a436cb9c90d5299e54b4c18994caa5b37a476a952d1db63ecc6da8f6d064266fc2398fa504f2358c64e90db24925ce486a941b332a56d4c80972736a6389c8e88dc9217243448e998bf27f2) (ReplayFast.packedGroup 2 0x21b63ecc51e90d328653ece7d983211eda11ccbdb81b500f659f2bdbcf6d14865edc76d99f924d65aa481f832124865082935cfb306425edc76d99f91eda290c239926b30ce3db4ba4836724d63ecc1908a4308e65edc86d8a3d2082166c35485712636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000000000800000400000000008080004a000000820040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000000000800000400000000008080004a000000820040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000000000800000400000000008080004a000000820040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 59, 85, 87, 90, 107, 115, 158, 183, 229, 231, 234] 0x4a00000000000800000400000000008080004a000000820040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
