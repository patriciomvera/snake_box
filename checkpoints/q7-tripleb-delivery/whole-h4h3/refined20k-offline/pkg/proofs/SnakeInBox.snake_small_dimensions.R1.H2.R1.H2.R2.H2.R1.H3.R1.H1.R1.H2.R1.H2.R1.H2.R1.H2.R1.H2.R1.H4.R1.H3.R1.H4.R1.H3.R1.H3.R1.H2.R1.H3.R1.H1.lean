import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023c470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x10a16f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x16626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2b452825) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0x10a169) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xe618c29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0xea1b432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x6a054)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432829) (leaf 0x121892))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6989b)) (.fork (leaf 0x14622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e234466851)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744c895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1be35c678c7)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ba36c4e89b)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15626c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4d62234)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca19431825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043f861) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437831) (leaf 0x128820))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1722dc5a8b3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8dd)) (.fork (leaf 0x16224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13623445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2cc51833) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ca31452865)) (.fork (leaf 0x10d197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43b869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2c45788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda19416825)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc31833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a815) (leaf 0x13783e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1be36c6b8d3)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b899)) (.fork (leaf 0x104a07) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2c45682d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac2682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1de3ac578ab)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1922a444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x79072)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc53897) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x14624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1822c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2c45688d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5d64234)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21e434867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043c861) (leaf 0x130830))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da394668c5)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a804)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0x15224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x1822c4578ad) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x10416f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc70881)) (.fork (leaf 0x1da2b45282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb7d68236)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15629451883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0x120890))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a62cc49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c169) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x72064)) (.fork (leaf 0x1622bc5582f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1de39c678c7)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x202384688a1)) (.fork (leaf 0x16228448889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1be36c4f89b)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2c45682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5563234)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b42682d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x133836))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234466891)) (.fork (leaf 0x1021c434831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ba354668c5)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15623445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb355f2bc)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43a869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc588af) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59837) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f636c6989b)) (.fork (leaf 0x13224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x10e1b1) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1d239c728e3)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10116f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227448821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2d452895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11b806)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1dc39857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043f879) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63ac5d8ab)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x14224447889) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x138840))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1d432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc5388f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0xf21a432829) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18624c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c456891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x102a03) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1341680d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b44682d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6565234)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0xd219422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5a034)) (.fork (leaf 0x1622bc5588f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e234466891)) (.fork (leaf 0xf61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123896))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x17a2d4598a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4561234)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d234464889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635469853)) (.fork (leaf 0xf61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc56891) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0x124898))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c3417986930d32066c0d1882310f50bce586870117821bfa178c18703450b4e1698b1085df1a540cd882b10f50bae54086d11546299a172c4e716290b8e414887a853b0a7414b8198859f0a9c16742e18d5a1cb216fc1b30d261b54347421384262da410642dd86f20dd40cf42d98396077439742d791422f4c45242d5916222ac0d142d192620b42169c16b11fe0b4649a81a2859f0a840cc42cd8a1a143c3d64115822604540cf42cb8a22138a164c833145e27ba163c8d711b2066a162c4e305830c5c18a819882d72c4447d816b11fd0af6186830b03310aee17282eb033d0ae67cc8fa8846308c47004295846237fa149c2311bf90a461188dfa851f08c46fc41d183a2345a146c1d11a290a2e0e88d1285130744688428783a2343a0f9c1f31a110a160f98d0684f707cc682427183e6340a137c1f31a0107de0fb8cea84db07dc674426b83ee339a134c1f719c9099e0fb8ce284c7002c66d4261840e321a12fc2071909096e1038c8284b3081c640425583ea31920fdc1fb18a9094e0fd8c5283ff07fc623421583fe31120f0cc37042a07846144251842a30920a5cb050295093e4258a1c849b0f44082424b8e6e2e8c39a424986260662123c73b0d321c1a122cb13106228bc4f8405d80ba0662121c1b10b9e23742e242359c26213470a42319bea00046fb422f8f6a1edc3dc87bb0346232c4678b20845308f435887a8844f01dc0384225961a1c1c5cd8704843f2a74513420198ba317c0fcc5d9161d07de66f81b319c107ce67e86b319fd077e6768b5b19dd075e68c8d1b030306043698b0c83a3342c0dc8d0c839f332c6648b55194103060768cb48017002c6628cb501ea002c1028207198a030463b8c871932002c10381f5198a03046638cad195e328464a8c85043e31d207acc8b16a63232060ccb518da2d1c637400b844a03041038c89040a31ec1008c6b03f6316c07a81d103ae077c0f981cf00163e9c7d28bea8017002c5fc41cf839e301a0f9c1f71821077e0f98c1e83af077c61741d183a230fa07ac1f918990306103820503ea07ec0ff8c9d193e322c6468c8718ee31e46368c6718aa311c07a81e103ae309c6148c23182e030460a40f5986e03d46184225840e08140fa8cb11966328410c8c99190e31e410fcc6518ba2d0462f42199942322c5a78c8c842b085460981a5182908560eb8c16840f31f40da8c7e840b07d41008c6883eb081410381f503c2075c61c8c3b1866309c6148c23182e02fc60a420783fe3122102c1fb18ad080610081ff03f2312a100c1fb18b107fe6208003188507ee62781b118a107e60e881f5187907460ef81d11859077e0f981df183907ce0fb81f3181d07de0fb81f91f4a3e8c5f441f980162fda0fbc1cf180907d60e881e1185507460ef81d11835077e0f981df181907ce0f981f51f463e845f341f580162fd20f9c1cf180507860e881d7183107460ef81d11815077e0ef81e11f423e7c5f241e180162fca0efc1cf1801075e0e88c0903ae077c7ce8f9b17c1077e0058bee83af073c5fe41d183a2075c7cf8f9d17c5075e0058bf083a32ffc0e7cb0917f5002e5828bec801300245cc800a838300245cb800a837f00245ca800a837b00245c9800a837700245c4800a800f00245b6800a800b00145988006837300145978006836b00145968006800700145958006800300045948002836700045938002836300045928002834b0004591800283472c2c5838b1c833f2c245828b1a83372c1c5858b1883332c145848b16832f002c581800883272bbc005418d956e002a0c5c9ab0015061e430800682f7217c003416f90ba001a0b6c85b000d05ae42c800682d3215c003416790aa001a0b2c853000d058e428800682c3213c003415f903e000a0acc81b0005055640c800282a3205c001414d901e002a0a4c6c7000d051e3628006828b1b0c00341438d82001a09ec6bf000d04ee35e800682731aec00341378d72001a09ac6b7000d04ce35a8006826317f4003412f8bf6001a092c5f9000d048e2fb8006823f17d4003411d8be6001a08dc5f1000d04662f78006822f17b400341118bd6001a087c5b7000d04262da800681c716cc00340e18b62001a06fc5af000d036e2d6800681b316ac00340d78b52001a06ac5a7000d034e2d2800681a315c400140cf8ada000a066c56b000503062b48002817f159c00140bb800e159400240b7800e158c00240a7800e158400240a5800e157c00240a3800e157400240a1800e156c002409f80061564000409d8006155c000409b8006155400040998006154c000409780061544000408d8006153c00040878012152c00540858012152400540838012151c005408180121514005407f8a76002203ec4c9001101ee149800480eb0a34002407385160012036c289000901ae12a800080d3094c000406784a20002032c24d0001018e123800880c305ac002405f827a000202ec13b0001016609c800080af04dc0004051826a0002026c0a30009010604d8004805b0264002402b80d60012014c0650009009e0308004804b00b4000402380520002010c0230001007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5fc1b944299622174c49f88fe884f06c42e485c487bf000421443dd961a1cfc2134353836202440384185945628b41ef83dc827f06cc0c2815d027d09fe0d8835283e3079c0f8421f84fa09fc10f4247848e2c32114c23304510c6658a8319059513fe1b58b7906d913f61b78b4506d113b6587878917521e1a273cb1509da2da427344eb89d62c52271c4e3162913ee2768b1489f31e1458744f58f062c3a278c789161d001e003881489df000441044e9837a2ae2272c9ef162506fe0df8ade89bb070429e44db836a17fa26bc9011621134e47e8b1084af000412b44d191fe2c42267c1bb136913360d9813e86770cec588433d867a2c421a0c34116210f8e0dd83e2867f0cfc58844cb83721b22264c1b100e1131e0d2802e898b06f426641af835e2c320d4c1a9161901be001806e835706ac58641ad835a2c32261c1b30d1d13064f88b12897f27cc58944bb8e0a2c3225bc701161912d64fa8b128967070457a400980122bea257c781161d12b64f58b12893f139458a448183621712135c0090a85096e58686d115021c120ffc1b30ed21aac34740f596262a2c1f983e0808f011c2c68b0c816309ac0588cd3039e33246658cd50cde32d465c8ca503fe322c0648c8c8163120412d8cb501ea120405881ff194e323c12c84350402094c10a844f04a2308459a8c2281eb328465280f503fd02c664580b11919069e0d38b0c893b25e4309896485570aac1588198893735343a18d4e892300242938542891f06942cf8572891b24fc4a28b2089132a7c531444f889e30d212dc25b1979110e2218f6c890f110c7b5448184b632fa100c20118c110d621a8c7088ff2c3c2ea847d961e1ee43c24479895a126c58f42ed9cc60bb473244639b3e1ef46d044619d6a24dc75b445f8b16220222ec75103b6068c002c005033d116e6ed823d1bb111666d68d9f16d6368222bce631166399222ac933125e2c82229c4ab02ee11da228c57f10f50dde36a86d903350dce10d820a84c7086c105825f83de07b40cc42558d621cb210cc1a50ae5081e37186dd0335081653c888283ef2c3c3c48bb90f0907d634b878083e71aa43db87aa83bf237446d819a83a329e44e0840881830ddc1b98b1e8017077c22881d103e607ec67d81f704be095400581f5040a081c66d8cc919ba322c10c80c1191a332c3128c5e8183319463c80c1191633240738c6c8183321c63a8c85193632b40608cc084ab095464a8263039e32a212fc263039e097c6568cc300163372228c1d71a49077e69c8d3708a2349c0ef8d2888a307ec67b8285051a09b60eb8d2283f709b4228825b198607ec12f8cae88a3336412d8cbd196a335c6658b571991096e0fd8cab195208640ffc1e1192107ee0f08255192d078612d845108a607ec0ff844f03c1114e1008c6288a310d4639444f9862168c619444b9bce001c6f444499c42001471144479dd60f5477444459e922a0c7a544439ed2101c7b344419f1207047c542619f2200247c9425f84aa326c1308435040a31da12ac25f0882080412a4441886a31d221ec69f0f0110ee35887ff0f5d10d6636809518dd10c66648ccb0cf619d40d1442f92fe15f443d442d8b0e25fc43d442b92fe161c43d442984ee0aac12b44278b021c22212c1610345108e20384ec88431ee43db82d4883f22fc590441d913a229c2cb8415034622dc5904415916a105220dc5d10f1510663c38b0e882f1a7c3c344159176068a209ca7b14d1104630086030335103e53c8a6885c30b840cd41379e5e112c7984133961e04dc099878282772c3c08781a3027605143c141358e6204d408781a2881b2c4c4f88bcf13e5102e47c8b1085f71dfc58741358e5a04d439842f785f60bdc0cf430f900a1aac396408b8116067a124c30f049110265328bc514d9101e1f98b12880b13a458a407386ca01cc1b54403937a26fc0cd43f58e062c321f9cac5161d0fc633481a287df0eac4bd864087db02cc05a819887d710041ff819887d311ec2418b1e87cf2c4447f8bcf12010f9647d8b1087c327b458943df8cee19e459043dd946228b45158a2f034619c43398b2087b73cbc5198f3087b3250c4a0894903461d2c59043d7846e05cc10943cb932e268459043c584ea0e141b343c38eae1d5459043bf938a270c0cd411d8cce047432043bd9aa635a21d9c9a312d90ec62ee87ac875b240c58843a190962a9444e42f194422f4c51242ef9eae06f47ac411d82220474332403796ce082a01ac11b05e100ce75a837b1d6d00c60198b0d150200c40198b0d006a00dc00181a5064a0bbc58742f5860213a2177c97f0ba20bd2018c033161a2a040198b0d00621fb45874031806200dc01a803312fe069417743959d0e3a721c7c15503350bbe31d860d05dd0d8e77a81bb1ded0d6e7b9835a86c30fdc271435f970613aa1aec84702aa288a1a3c3471ef90d6e1a38f7a86b328b45158b2085eb172c17a41f183e22c3c1abc7b70f610d5641c8b1286a718042e243518d36068a1a7c7650d1d0d0e5688342869b229c5d188a48697222443e434992762c821a3cf77037e3de21a2c97f06510d0e35887a68673183431d433383ce0822195c6d114dd0ca630389a312cd0c963f68b0e85df2c3417982ef16250c863968bc10e5d0c7645688af16410c3631d8baf0c710c1e09781a285eb)) (q (ReplayFast.packedGroup 6 0x95406bc0d70e691a1e3da86868b771edc2dd468b906a0812344c69f1619050e0a184188d0f1eec59046859d5a3b0a341c23703120822199c23306651a0616a81a3107e229a12dc25b0cf32ed41fa4677953e0952331cf271e6d198629b8447068e121c136835b0519197655080088cb7086c1eb465983ce182c5d681f08caf211441589bd09dd19563dc81a28ca31ee426d464d855e0aa412f464b8d961b3c0cd46499afe364a323c63117a219162cc8aa3114518c62cc8aa3114118ae2d083a08c531ee43d6462585aa068c41882048c471ee42ef87ac8c43160c43e85c902122e94320461b8b96120230bc3e1028612d230ac20916ba083a2bcc5790431182e35286018f6e1eba2ffc14902721eba2feca790bf720d42fcc87b01c2220a2fbc5830cd219022facb1314f226dc2e145f3962220d456183e48be3161c545887a8bdf125c23b45ed931a161c2f5c5d70fda18ea2f4c6d10dca0dcc58641f18d4a07c22f3c6b10bca2b443d345d9818e08cc08245c98212038431e411f895e047c20c45c58cce174431f45c3962615ac2d245c1954e12ac44e45bf952229c453645bd833616c410c45bb8d521eba2dcc18f032209222dbc5dd0cce19922dacaa504a916ce2be82188b631b7c36d819a8b5f0f24057839a826b22744508163026904c60978131000d05c60b884cc8b5b1b845518a628b572c442e78ac30a472c4441a85228b53174c333863e86af1aa41ab45a783460b5442088a68b4b2c4c25a84bf1062165e34e81a28b1f12fc0b683e08b1b25c44be83588b13108416a85778d3a13d22b9c9b91376066a2b8c82b09dd15be2ee87b90adb1ec45df87ac8a0b20a4282453f937214fa2b5ca2f0ad328c40d1453f905a14120f5c25d04ad015e13e825680a3015c02884e283d32c5428884e303d607a40cc415b82b613320e4c3fd07f606620e2c1c50392067a29cc0c707920e6a1f9c3f3162514d615982b5033114be42284ee82bf057c0ac8a1c8a4f3b0c76280331d523a2c74a4523962225d41f2451f9e223c92148cf051dc20a4228dcebb1d9914667488eaa8a2f3a4475245139cd239fa11ac2351ca5143e71f8e52889738fc72c44498896112225ecda51b7111766bd8d8e88b735ec6ca426f84de35a2059c0b31a89113e6968d44888b02cc69f44439a5a34fa147c28f0a6a3b3a147c28f0a5e3af2147c28f0a4e3a9a147c28f0a463a4a147c2710a3e3a02138c2530a3639aa129c23508b6395211ac23504a609c41478e0a846b08d472042538886094c28c8dd08887110c28b8dba88870a1c2898da6850f0a1c2878d90850f0a1c2278d7c850f09bc2228d6a84df089c1438d54844f02cc1378d4083af06c400982bd044d02ce13381d71a5d00be007800d034a015414e802e80e306c4059807703ca01c2220c74903a611721a7c6db137606cc3568697069d10d629c84bc83c3078429f421583c232e410a844119a1099e0f08267086a32ea177c2ef088514ee177853a8a6f14dc29d45679e563cf22b2cf2d1e75158e7958f3a8ac33c2c78e455f9e163c6a2aeced90529156e7588ec88ab33acc76345579d623b1a2aace871d3d154e72f8e748aa3398473a454f9cc239da2a6c28b1c9508c66e282308a97371c11845499b3a36c22a3cd9b1b6115166ce8db28a8735c46c3400b801635822a0c00b1abd14fe65c826683c314fc0f08c928a7f323c65342619f020982146cf7f04c10a167c08f8484db3dfc7c240b181623522128c0b11a8d002e058800b1a9507ee1288d30816314fc136828d050a02c40fd8cf88a7f094469a453d84a234ca130cf8304c10d1e7ba834688873d94221453b9ec6110a243cf61090d0bbe7a382ee8a6f3d14177441f9e86107a223cf41083d0a56773829485273b9414943639dc60d8c2238eee86c70d8c77d45359d7214be75185279d1e148e73e851f9cce146e728845b846a38f2145ce1105150a26707828884f7383413d44499c1209c211ac28f08b6112470382351c2d11262248e2488b738bc71842319bae08c2134cdd504d109666e982588897373c129428f8a320a3c2258dcd08b63772225c44b1bd514666db85179b46144e6c6850f9af2113e6b384459aa20a1e69e826f83ae34aa133cccf0429075e22081d7050e09bc6788ccd04cd075e0eb8d1c888332dc21acc8f194508066118200857330841004261857209842208f8e84c309847cb42b9857210d42208f8c886b09847ca42ef85de3d542228f4e85df0bbc7ae441f883e3d4c2228f4c883f0bbc7ad4295852a111c779429586c63bfa149c293088e3bc2149c3631df90a4614884471dd90a461b18ef885170a2c14882351c3d0a462248e2c851738bc71c428985120a2c11a8e1c8517112471542899c5e38da13dc27b051208d470d4289889238a213dce2f1c6909c6138827b046a386213dc4491c4d09c67178e32846308c4138845b1bc909c62258df284d30a54134845b1bc509a62258df084b30a4c12c845b1bc109662258dee84a70a44129845b1bbd094e2258dec84a3094414580b119ea09ea128c1d71a41085610a828904e209a4679421583ae347a100c259086a0804129821504a2113a20ec6a3161d10563da87b90f761edc20e88410346165c4508415083d0f664a383d8858b2c5428582c48a132c5428882c48a0b000442388208a03) (q (ReplayFast.packedGroup 6 0x1e062cd878090eb28bc4218a2090e32c542968404899f261c267486f8e7e1cca436cac1096521ae298852d102d219e04b819a903b2c3c40e84ae903f207c58942df879a0e6a04bc09b012e1d7c16f4865817a030c0cc48638aba157a137c22704de0ef435f8d3a90c33afc42fc7891da20d8a42eca451e61216e31f8b9b0c811b2639f86c88243332c0908cc8909f21444b28979109d2166428896512ea213a42bce631166399242ac403105a13ba429ce6316fe399228dc51b0521214646f83011621213e1808b1089d72c5424f8b8509d521164d1883f8b42228241cc9a312f225b23d6c7ad17761eaa41bc7610bc6186a085c2330215093e54e824e905f066c409c60d0b961d84409482582f205f40cc4823953e20861038a62903f1a7c53d83e0903b2f2417d481b9b16118c6c98da88ec72c342c3876290333cdc223481792d62ec44b146fb8df62c4240ac8e111c6066a409c8e30bc61202185c30b04ba0a5c36a47fd83220034153803b0ff911666d784591b16364a408c211169a0822407c56b144920261fc80568ffb06641f684c68d9f167c367857b043111362268b1e891f1b3c24747f992f225923fbc0bd09911fd66cf877d1b410766586821b035107560ea81d9163d132604784c8815302a405581988fd71e1c78b47e7850613f23f2c7e5151212ca3efcb6f06791f6e2e981a2820b04145a58106883b2c4c20e84ac8fb3213427e47d586d62dd41b4434196220d0459f833a8d6f212435b47d18fc6175c31d47c9961a12143e447cd87aa0d923e5c9490ad6000c1c2819e8f9301140d347c79286068a3e1c84909dd0e864cd83a08f7f2a7c37747a5847a1eba3d1c1ab0f3f1074589479988ae39b23cac8830bf21e523cbc83514f2220c2fe879582de068a3c8cb1503ce0b2a3c7c2fd01720f1c38341d39a9a353c0e981db033d1e361e8809306c90fc633383f08f17069c03081a88e7b25fc4b3472b85fe09f40f5407b80f6067a37ccb0d0d3e29ec25b46098c1218fa328cb13105603d2316c1b90345189e2c1862d0c4e19440d1466196221be426942b9857219822aec72b0ab90a4639e872b05210d8e39583628a7b1cdc29e44498d1e112213dc68f04f50a2634782888a9b1a3c2a642518e6e09420fdc73703f502ce1008737016502c639b80b084a71cdc347820104a508d610087370d1e08d2143c73704020a1a138c2010e6e1a3c1388e7e888b080439b844484df1cdc100826e844f1cdc100822684cf1cdc1008266839f1cdc10081ce8a87002c2a14537857214da177c2b905dd14ee15c853a883f0ae420f44478572111a2b0c73d0ac1157e39e855e85271cac14942958e563b6c14a47898e7a3c1a3c3c73d1e111e164c884b28f0709f41b247818c061b8c2d9477f831e06440cc476d94e229dc59043dd961a0f742c0873f0ed91df63e587c703451dee3dc81f68ef3068c2b5884114451dde17383e3163d1dd6586821b02fe069a356c8470d591db65db83f48df725e437d476b8b422a9444e476986fe0e1c58f4767853e0a940cc476582f20dca337cccb0cde3322361cb111d1a00cc36147638fda12da384cf2f0e123cc23adc233015a083a3acc2010e6e089c24d83bc8eaf25e4308896485cf0b9c1748b1e8eab1ea45e487a68e871d8c5874727878e0bf41b2454194f229b2005c7370a821d0c69d87410e4e002a3a1c25100151d0635f8d268e7b3c044e38f028e6f33b4589841d19dd0ae65518f50840308042c582b88e573b7c4c98edc8e4f07ec05846198c321784240469b815a08dc34d4725815a05f4382472382fe1c7625184768e37126c694471782fa00e238ac94908151c265258a4903450eee1dd839a8cb702b432d461d8336081c30e859b043109d613a837586ea13f2369c6d3144907fe0cd8697040e2c3c0cd840303fd1c1e1d3839a8d5f0a0c1e3836e8cbb2b9432e425b961a1cfc368825a85bf066c1df86af05bd0a062cf82808e0b015401c428184ae1b541408aa3113900e601c84c68b4b2c4c0d185a5106205ec441433f83f2175c19f47038cd2038432045f78cd2160c2fb8701974a18f2314c5dd0c511bfe335866d16411bf658888370df7175c1f246f9974e0eb220cc419174a15da252c4a508ed09fe2f0827e8def1fb42c3830c8aef2c3c3db857688332c3c3db869d08311bbe540832a8ddb212c51442f3961a2a2c34f82f28dd71fa43f8831c8dbf2a8c2d0889c8db7162c2c384c702fa2c3236bc7f30fda08340b98b0c827b12bc09e84f88dab09e412b4601807a131a099cb0f0266180231cc10901c218e2369c16714391b3610d817f04191b2e16a81a31062220a364c73b03451b1e41284ee8d8b3c8c79946c39d2a0ec67548ebe842b2c3c27a8bb509f1078616a84210761073e0f081cf0429081653c887f173a0812344c21b0d122c3a360ce431cad1afe6a681cd1a9d1af675a838b1d6d191e45886468cf33c4c79144bb8cf212ea06bc2550d62035a35dcd4d0ea2353a35ccd771afd05163528735028a1ec235bc84d06dd045635287af028a1cd2086c10d00e60452088c7b10236044426846b58d4a1ec40a2872e82470eb409183e48d5b20a427742a9855e0aa40cc41e383c607940cc46a3845a0832350c8a117a2228a34dc21b02e6083234acd4d0e92353a347ce0306aa3812346c6b1153e) (ReplayFast.packedGroup 6 0x1d243a881a293df211c10349ed8ad6289c17888410d52068a127cad1049d27ae35482f093d31fc43f48b209367216c320858b034d00c601889b293cf15bc0d14769846a144a27fc6e3125903ee025802101f61e2c27f80730ed2067a4f2c79f035926a6308857d0c75254e453864512a626a40d143578bc20d5a41bc60d106d27864518ba1114d1bae5668acb0dd5277e5618418922f245c4c2422b842e08ac108459d8b3a16ca13fc76104fd277641686fa93b323544cd89688d47085c351498f80663a2a10fc84d14462efc10f48b78f721edc34388b7034526062cf85b2890f0b041ef435b890e0d6a473c97911aa239a49dc4a705cd239e303899f12d109be4c0893b04dd0806473893b130208023acc98112761d6215cc98f0571144e47385128aab239c2aa439591ce0e52059c93b016508d649d898104690a1e49d8981050d111649d8444844f24ec11341cf9276073a1dec9810779150e4c08542801726040058d711b110d1e4c7834686b7263c1ad49d591ce3a0a4e5c9811add27164c08d6c9383239c74249bb931a17ca4dac0db0c7526ce02584c693631a9c518862c8cab1edc32a49af92f22b9c3098964935b00f401749ab95a21cda062c03d018926a64bc816a893b2b9c24e427195ce184c3ee42539302239c49d82530a26214c1384993950606a24c8c9a312cd0f3e1e7826a899b16140d1415782ae0504266485390a6393a4c7cf6f15a63dc24c5c63f173a190a0a1c149028526262858ad30e6d261658888d512f213424c0cd630e8635924bdc7eb1e4d25be3f4800692d72b9c370848892c72c4c51784b4897b1b44534444992f22412181c4bd089101c6048830300e1256611988650c291b3e30886ce8a37145c28d495586da2d241b749518466031c30a44e58f3e13924a1c9a50cb913be0cd881509dd099e133893b9916032464642f58a220bd2454c9a3115124e63c48e5a8cdf2c4c53c84b4864f0c9c1b744d39622102c5eb84d284cf099c0e7866f196924de5888975075924c654f89b714d11f3e3f987cf0a9104fe0e4813e8c5b288c5ea8a248bcf20142f340498c8218fc42d80490fe6069a1c2c385128618b2496c59f0c2216ca28ac2830a2a1e32495c379011213fa493c2591b5236f2492c30112390d9e1b28b8106cd247e361885e923b0b7413a836b0112067a48cc4f50f3e069a1b1c97906c524363588a28827b11f409e43638bae241212cc36304b108061b1820088930d8c224426986c609a22a5c3630a9508c61b1823084a70d8c129423586c608d2138c36304e10d36141834c9073181c41c49038c0e25fc4b6462d8c5a067a480ca9d14d9076e1ed8f36818b031402984c6807f00fc0ed81d889bb13dc26e48ff900a1ac42ee87548217024c085482195462082182c30511be2c42020c36f00820d9247ec3a305fa0e6a47dc98d0b0e18ea47ccb0d008a1dd243bc09f013616843c346b9937e21da22ccdad08b2118c35c47a5841a00dc3d2486f8b3221ba3bec77d161d04560a28bad0229230e73188c31cc923de2cf889c91eb28745ed8a1e91e7201435887b291e31fcc2a448ef8b321cfc39847db8fb62c42112c6c90d3e0892110c2210a911f6e3ed82d28cc32c44498866091db266c4b4473b8d321edc39d84ca91d708cc30a43639b961fcc6e440b186c602c44748d42816302c46ad48e99a9a353c5b28d3a91cf39ec73c830511be2c42472cb130d3e20d4256c4ad17b60f8246cc9b7153e29e453741d783061a22054c0a903ad235e58984e5179a12fa0e5c095109a24ac1e88364838f072c0e38b1e8903173424046bf9a52113c5868d571ab21afc69d844291a702e410d8037806e08323fcc1df0ff123465668008919b11fc09ec13d0345232e569850b1439229641481df09dd223618080c106d921e623d85ee8f0f081c39645898b421622230cebf1d82118475085168eb72a8c195434992720d2239bc6b1153e2872330c8330cc11a3e2c5887a8b13201412a454984162d4410841bf957606fa2a2c5490a8a367c6d08d9716d6362a2b0c52b07d6138a2afc1e70eb509260088017049209dc1e383648abb162458742918aba0a4214ac295052109ee14a855e84b3096413d425184a2356a1b1c0b11ab90a463c38560851f1e1c78c428b86c63aec769420185221a3c1008737051d0a26144868f0516393242ac2891c911e261448e4686c70d8c3c442939dae0a4a3f9c7f3161d1cae05188788e2f100c44646d5802a1b5204ec09d10a91c1604c808d104519663a1865882ab0554423835d177e289a36bc98d11491a2605587048443086c1108689096d106620c8b0e8bd31f8c36b45058dc217a2247c8db0a0911364db8b1285930b2458941d7801a075a04bc09f012d0c2e1fd830a87f30a841fc872a86a715fc24741379e5e3cc409b844c862702d438b41e58ec2171c2ed848081970794065831306a514fe46d853e880f14c42038404889f14f42274801847a200410948c986b206143f4863e918308f41198754917b20d453c887a83ff07fc58748b9962a0fac24f48b3842e0fa2452c5d71125226e2c18880912720d4561890491233b54149488f8b421cb243cc879162522360cd82070d561d7c43b46d583921b52444c23d046e2a8c10388878b3e04d243cc56b0d3a139237ccb0d0af61be243bc6970985)))) (q (q (ReplayFast.packedGroup 6 0x29a2068c0d1162629ce53c8930835f06bc3cf83e08eaf204410980b504bd034635680d10c1a081a068c6ad01a2296c5298207161e1d840f2897515561ac45898b0f0bae20d4561855d110a10642c1877881a32aac43b86ad0eae034436e8a19040d04ee09d872e94df28bc4208a268b2f165c20640a58176029405b877894d70a3c79346c7878e0a643634a6795961bfa17ac1e705e929963f9881c8eaf25e453189650eae18341df4a5f8c1a184406d4a57821e1cba528c207108e1daa527c00104c528de51b86fe819b033431d4a4d961e1d843068a4b827a01fe03f863a949321341b34a4584ce196c650437387da0dca3ccc79913a9290e05c83729483395c51a487792ea2592355c6ab10ed0e061c08389163d1c961578724947f06e40cf4a3b9b8209a21c2c38b07091e0e285819905821e0a50acd5713891b565338bdd14c50a7614e86d4862f0c5c50a4a398882353a30cc5cf0c311b5616086d5033128d673689d4944301140ec44278bb6109a50fc4430779011e023804510f5286630687f88c331d8430c4a178ec2090a139c27309f928560478364942329e44db8541178e29a2354c6a914621a74507c7b70995281e1de8d8093ff0ef422e408b85ba022a4a4ce451cad0e164a4838485c3081c17049fd9d5227e673689d51d2927d641a866e93cb15ac51149b59a9a353c0e981b50e911f363e68968935f181c07d498f9d522182045c36f06d609cc04542599b7a09624a9c3bd1b02364a03dc36f008201ea48cc27706c904ae0958b1e84af09dc12b4541936e150247cc9b7177e2b34331ca770eda0d645658a248573158c3f5866305711976566865c919b26dc207483d909a0d92404c58310f91ef63a98b2088c33a5c7548461131e3afa356c9c30d591c7627c84f50fe62792261c83514f2130a375cb13158617d2243c487033100ee01d802e8d8f0c441d580b90735041604981048d1f2b0455e8b208a272c4c41a8a7915860f8211ac23504a6144c1768e3a836f06dc58941118f720442261c69d13ed05b6287851282c305b40b08a22895f1d7c3b0819a887b2c3c561843c893b367c3de8da088ff2eec398446f907a1b1a232c311075616ba222c6ab098510a60b4840a87eb031c34142cb86220b2a1b1c83508150c9657387ff0fb900860108b0d064a1fb45874325961e008458685d716262c3c56182058d3e20720facb0d0e7e16041fa40218042236c46e8b13161e13fc38b40219626008430686110a7e036e38b8b0e80432c4c29f802112f2259452e8a5514c22c3c4d78b131586081458a846f08d62aac3ed81f50832036c3f9820d07ae08f412a80d70b3e0c940d140db96262c3c56185d712f211bc40e847f01b61e7c34f8a0f04361f220c3cb13158620cc0c38362864b079438b41f58e860dcc0fa42c78c260cca102cb13040a237446d8b0f040e24b438b4281977e27d2102cb1308d62c54010849d12f203245878ac3015a030c4b4899712ca297452a8ae515c211a4236846f155614fc3ed81f501b61fcc3f4854906b207b412f82c11012087c12b40db961e175c4c5863b01b623320facb0f0bae25e43a187cf0ebe1d844d4819a835734ec22240fb934625a203fc0db0c7d012656181f4804300845898b0f0c1a184429f871680432c54188868f1626031c2358b1513f22c3c56185d713fe11a4232846d08de2aac38e841903561ae402480c713f22c4c2358b15161e2b0c2eb89ff08d21194236846f092a128410287f3064a082c10682810a16015c2738021007a18040d48063079214e403f80fa8043263453c868b13fa10840108918840b11ac234846d00ae031c2358b0f1626175c4ff8ac3095e1a5c23e846d034a20d42ae83c9040a23f40ef8522809326dc3588979142201243f983250fd21fc4106823d0dd60b1c12f8257109a087c39b8a2d159a0f241ac88fd063a265c47b81df0852254a375c7f31626283c34587b90dd61e92163c6b116262c3c561803d0c02069c0d485a30f3e1cbc27a82c90ea21952024cb13136e2c3c56184190bae11942378aab095e11f43cf869f141e1de447c89b500910a0635c899b058e0694140825e8d731b7435586b880af2c542858057105b097c27142c7858e281c41641ab818e2c544fc81ab0fe60f5a0d5caab08d611b423284691626031c58a89ff13f211bc2528b0f15861a0c4db85d7095e11f43cf869f141e23e40d5898b04be095c10f856b01b6284e4bc863a941f2c4c561898d036f17f42fa41ab807a18040db81aa8e3b11a423587908d1f2c54188846d08d21194235846f0e3a283c35880c7162a27e44ff8b13161e26dc55583df12f2284412f8a79106a0ac406180550c02131c4bf868e9423175c1b986150416138c11e87f315a61ebc4c5863b0da6036c32a4a0f88de11ac0638b1513f20cca503c5e3090127e64ff8b0f0fc61b843ff8270888b11144fc482d905a1c5a4ffcb1506222c4c4db8b0f13fe1d0c58a80c708d211ac55584e30eba18544c487610d6208f442387171407167c3c3482d8806280a297c82d137a14ba501c82d0a5d27fe587846b0e86031c3ae86829377175c4dd49fd8c02131c2c5898d106a21ea0c3c187096927ee53c8a6e93f30ef438d826e93eb029405b89ec93e70f2c4b647db962620cc4b146618cc21f6a38ac5d30e2927c641683e48e93) (ReplayFast.packedGroup 6 0x77a1e7c507079d127e561857886470cdc191849e88a712142294ac5878e0e6a134cda904d12b064e38a62944f289c5df8a2292db1e244b64ab9936e0292307c5830cd218f2127c60f049d2ade04a856c956b1d0c30a4ab39ce21552548c30308c62c3a544c0c707ad296e65082669443288458640cd97ae03340ef4a19906a21ea505ca890885272e3f9821b0bae26a24e0c6b101ae17fe3d385ff0f5d269e05686cc916f07bc05e861482db393c22b816c8bff04642ff48b5916a22da4cec2a308c924d64c6857d10f5034658980d1161e09fc4854911847a031c30a490b89fe077a40dcd7f103503460688b128da71ffc3708270801326745678807001103460688b148bff289436985ff03451e5e3f9820c850b17743d84261850a0982138c7e304e11a4658787b70ebe1a4427a47518ea21cba3cac2d50f2d18ae12f8a42825304a466543ad934e18aa091c1230f2a0eb2484c74308310ece30f83b285273afc14948ed950a28ac25a486b88c20a4a068c02101a120de505872e8fa3215472d47978b32228a111c22309b911ae35287b708d5132616084c8890f0fac243468185aa1a042cc86a08c8f2eb43d846398ae615c40cd45d38ba624d448245b195a6232c42687a7012a0db22bcc19b0ae60f8634b83e084ab16c40cd859f0ffe0952183c78b033d0a3634e830684db09b414642818d622702052c281014903464358ae701a111ae3d88bad0c15112640d825885a31d143a38b20849f26342be87d081a321ac068824f0af21124586894d0e860b443234449889215e4127846b161a290c3728a79155629a44e3852e889315e443580d108d611245864455971e127a224c98d14f22b845728455131a20d453c80c70c2a18e40638615046e08f44ab8aab161e203436b881306120e8c49a82df089202342014639885e2c3c36b8813106e24d43cb84030ae21a94488890f11810b7e14c82de8af321ac12780d108d623b423580d1049e21ac31c8b0d15560b4410d855f015a083c282823d0af123b631c8975161a2aac47687430c8d23b610d80ad14f215243b2850502fa29a44e382c48c8f2c3c56186d7083224d43cb42d18e862c3c561880d0dae10641688647110b26b4185825e8c7325d431c80c911d918e653c8ae115ca25d422a8b0d153225d441a8a791556185411e8b0f0dae175c409827f0af2296c37286e309de1524488890f0fe61d5435282d10b0618e44424455906a1d0c5878ac30dae175c20c82d10b06221446786390fd211522bccb0f04fe204c36b8a7914d226f42018a5f139615e4484890b143128e60e7844292db396c319ce71128514be188896c88932c3c2eb8ac312c2255c409852f040e20dc53488870b3e1ee449a85df09b60864224863313c6207250cc2d10d4a1d524e5c97910262a424b6c50b09c5230e51a89d51186143c3fa830290d703444bc899b0a5e297c4b6446b88d621aa4e2ce3b126d2706568884b11e924de2258457146922964ba89371752135a435c86b01a1222651c8d4c8e93209410944cb9a9a1d246a740998d3a132a046c099011a222209fc1ed002604fa054c013002a02a23fec09f1149180e0468a188b3b180c2ce454b8022003c3fe42898a960a22118c231051115362a5854c868f08c42a64285868e0a12136c34704d915564e085549377270474d494393823a62128c251139502c605889ca84d3370c134472b9ab2271210fc27d043d1c7610a871c8ac3158458a465d900e1972163c0c9058d00fe01f8b0c8d73029c395409d8132027230cc8dd0c3109fe3af86b88157172c13f403b815600ea406c9bb16211f3e40689428d871d0c3e7414b8f3e052a230c4610d8526b60be89ac9563231c46286868af316442bc4175830a15ac2e9898a818b0a94062404980922c3a062c17501891f763ff875d0fb9261e4c3876c955f2c4c53c883507c12ab6306861103352aa64cd881694fb081c10985e3118124b64c68a7d12590ef61de845a91ef266c47b4aa7904a098a54cc23303ce185241bc8370e2d21ae4cd886a925b1fc4436424f81a2093c58789c3106e0efc103892c952b14b454a424f8d62093a54ac1e712a11cde568884913861cda548c19b0c2225a2547cad10bca2014358875487630ec4149404b8096067a35fc6bf1389275673789d4951b1e7c27a46c78a5a1b1a192c6e1064903460688b14951332d40e74a8784ce1a6c65046df93461b7a532c2d510891aae40286aa8b9f0f2407f8364824f332c0938cc8862f0f4418b40d181a210e42858b0f15561ab4589897514ea081c2e785ab11260c045c384fc9433026c50c4a1183521e8c53249ad818626b20dbca1b0f5d03460688aab14222c4a095cb13158606da068cb0d150e03440958a890e86290c3728a7316252a2658680d1150e04ac5478a8d15112a3e10d80b9006e1b945398b1295132c3c2eb8b130ef6263454485830dd52a365878b0d01a22a1c58a821b01722a3411e82130dca29cc5894a8d8d6218dc4c68b1315121b5c3dc811b0f612a2658986eb14f220d44588884825714b458a4129999204a409540cf8336033c3c34a8795562a1c53a8b12950f03445878a8915c22b944b08a5314b62a1a544caab0a822c4a071c0e301aa1cba543c5d7131a2c4c41a8ac30dae12d45158185131619043f48583091a1baa53aca79136e)) (q (ReplayFast.packedGroup 6 0x15b244dc1cd0e71206e44d88b10b06192a394ccb5039e1afc0b18393161d1c46415883a8d37271c3888b0f09be271c69481fb161a1d0c0e78267196a328434d872907fe097a394c9c70ec51a6e0b1869b03ce07bc69d81c91a8620145898a150ade1ac454f86950d761de2388c6bf04be058c1ff876286df1ca43888d3b1a9e230a0b1cdb51036096203ac6df1546058c422406d80da01d41b749038242049c51f843085630ac4481476395ce1d8a481cae70ec5230e6a18a149077240c58947c589be017c5868db504b2206c35f81cf04ce32d465081030099178e04a85e307a20d9a3cec1cf0c0e32d23cdc79b0f3a1cb2011c0230b5d12b62568b1282170f2408547a18e621e8439947c18896230a0a4cb130d3a05243e287c10eda12fa413c83b104e13ba4ecc97913b1242655186d491030c54440890895af365c6d64ac7962a142c18084e694832384103473b8d4a1cea47ace4f08ae2902461c8f511852a5e4db8a9f1449223e551888e95271a9c54b87470e71287e021806e860b2c541cb89cb0a162c442718979060a25a2486ca9f121928660688b10941f15ac51349fb92e625a21b0c3611629272e58a850b06291e4658a8791170a0c524dcc27703d50b2e1658b14896f12dc58640d981b2229a3d9c1a30caa177c3d9450d962a143418a4115822a066a4d9ca9314e229a2481c4b51772130247ec96717b2259247dc69f0e150cee58882dd06751d8e3708a9f14c50b8e4c682e28dd32a2c34f87628b3b1ba42ce44b78b0e12da43ec57d117918262eb8608867b2c4403c833c8c972f3443e44458c96111247ac85314690d8628583608c03060c153860082331ebc08c87a691db15fc47d48cf961a161c179474f962626dc40f44cd8e7e164439944bb961a133425d44e9919e1d3c27445e78e86079c2f344798d32283a1d0c23d046e1a32043c5a300aa0e82042c087010a11e41e7481b83ce2c3c6ba881a914b2a7453744bb961a1b4436484ba899f24f426748439346240a082c2330209083611e87ff04190d0e56986b10ea9045640a845281af0d0c2ef8ad10d62045406b81a30ad6210c51442758a160c0413a488187e613ea248c3d3092121fe24282cf02ed20f65e688808fbf12642548b1e8f8728bc32a4795909a22723acc97514310d36426834c8e0f2c4c34f8a7b0b1d164e2c982188da72a745314663847a08dc2da445585fa1c1a1b8cb1508aa101211fc28307a20dc20cfc6d10e9100b62888093047e01cc083802d033d191e569850b11e9183e43f8882894b140c563417782ee12920d5c267035509be3ac826f161916f60cd859b0b7917663f987e3041516b61e488fc84a309446a680b103f634a46938b631a9d11462288b108af32f74331452f8af22c4a291c97513951426051879489872b0c261409f813e2be225ec9b915ad12e655184bc88a726e43e143df82fe1f7a1dcc29b08a5088e1dc8222873323b458943978a5e2c521c9c75d0da50d7e55584b8862b2c541af84e283af191c3d7413f862a0f7a00dc2b103ad003e007813e8033006c00c81d2803b007c00e81d287231b4420941e98c7e1fcc4d941e3953a27ea065c8a51621024641e876a8047008c15a839707260acc23881e880bb0c741e582d680470e5c1c980230f22074458940238046032c048839707260e644b0894d162a1e4428881e7080e017401b87f3162629cc282860f161e01ae2e285f480bb01ac012805c8047032c0488391072e0e4c1cc80930bb2008c58a8791066601ac02e40cb872e0e4c2d6879081230054009800d072e078c28489c7012221340d88015001a0e5c1c98a1f1626257453c8571040e2a8c5344091819607e400a800d03c602441c8839707262c5450f851116262574203837110e20cbc29145ad95ce271c2d64a1f83d20744589442395a6108a274ca9709d106ae0d58a1e86a329ec1a847738ee61dbc4c54af9961a0ddc5408af895eb2bd45874af98d261d8a57bc2d51012189243fcb9d10fd2bd62e8847c95e717442b5433d86f20cf203bc0770fed2886586848514412bc612f88650d0505960b2816f113d238e4718aa895df005c00882c10a220d92576ca790811287e69d8b0d1a4e126c50f4749936e1d223e1c82b0f852bae4bf85f686d321344258368821b2a9447a404b80e6012c0864adf87aa266c1b54add9d82217a054c08f015106b63cf869f0359050e24684d2823f047c0a181a28f1b14443c64adb906a231e53c887a918b2c5428581c909cd08be46388c5045d2ac658784f9156204f21efc3ff07bd18ee3f9821b0c751f7e3728749953e29a2026c3ed0c2a07bc3a4402d809a00b41b5433b96221f7c19d44599afe366422c474984361d22044c01d0032022416e836a85032a941404205961e1fb41024ad98bae25e431f43279336212c44e431f863e0c9a13ec2ff04fa13f24fac9f51625174e4c685d2913722c444d416d9c7605b22d5cb1111ba16aa56bc8470ae1074e0e9849b16190d0616e834095ab0dac1ea889c959f12143914ac9813a066a44cc8991625231e34388c7045d23ee5458a188b9b173447d48e5872a155a120c24104d51146228812291332b0c44c443d8bae10f21a8cb130ad612fc3ed835091332c4c54588e4912b226444a8a2690bb21747974139827205243d44ac78a0e2c7a228cbd708a2) (q (ReplayFast.packedGroup 6 0x15522a7ce711375032e42a80ca8a7b215472e45218f12032a287c7891cb909666d5825884a309446c1450d84a23612005c251001502c60588d828a1302c46c2445b8162002a137c26f08b51176137845c889f09bc6c0426784ce113a275c2670a79073e0e7844e89c3029c270420392aa080a1e6c82703350166303805885cb12bc1e640858a5a0b92040c081010910f621e8b0e86830d0458841e18c0e0782192c2ad064913961568aec80470bf40114491847612421dacabf0fc9078e4db81e2868714441a141a981421422018c0c3054e0644018411d83522c5204fc3b50239026e04d809e859b028c166445391c2114a270c6c90d321c2a267c529133907062a281c0806f086c01b437f86fe36d42678d85046228ec6ba84588383070411844df9546103a0bbc1cf0a79044e1fb817681cb362c2318ad680f3044c03c80e4899f002c6c2854485ff0bfc4dc44c7877e298a249ca9d0a810a1e1438a9088bf25fc30988fc800b048409380050861111616e87d884ab2a9412a4023874e008a1b1c31d0796229a1a0cac306c50c1e5888301068109965868265090a0c1a15dc2bb1629110e4168b1481b3036444e443f8c2e048a20bc8511629104e06486130411104658a831110e10f360cd869308890436358810c878b28d44ea88530a1d0ece1e88090875b26544fd438b936e104a1c3c2d505ae2a942cc85a686ff02c412881fb0a7a34ec5438d26805300a4562436f8aea164a1a6ca01106d0c96299878e86371c0432043138cd61fa4304430f91de2eec437430d8fe61f8410742e5879a031c184839a859b02ec3be42c59d6a250475b42c1961e1fb420b42bb87ee1432158c2bb143d09e6588827900410abe358873884f30d541f241e1900a078201bc17f006d09c640285b684070db427e809515a61e9a0f0c5a1134616da0eecd3b0936230a0e0c4591475069e589878b034e1f2c27241ab94f220ac43d41a9880a2e44172402995ce1b840648b0f0fc61f72013c027005206a20c1c3f309d505f60d5845c82f71d3439a4017802e004458a83fb058905863708ae711b104d642484ee823b0874290849309b901de180819904be01da065c54f0aa2214c72d40878a162492012c025196a073c35f81630ffe021a062c8d9162502be4d18847113900965878743004a079c58680af0e8618143f18324815f058c35f8a4500f620142b78d2903f62c3435f8a451a76350c50a84cb06de2ae4589409183320b0448c407b954a1622036c3d1012609dc577404184ce110a012c091161a05f40128091161a097c10181630d7e073c65a80010dca2a8c2d08173061e10444d185a1100a010202cc5a1100a268c020c5b7026900960488059004a34a40fd8b0d03de20940be820302e62c3c0b18d3b0d7e1b946a181cf04ce285465a8ca10f3a01ec02082bd00ce2862020caab003a006413c80410002267c40985e5015e166c38b8b128083142c1e8891d00822c440e9806d01a101ee0e78cb5100a007400c807b0d66223a03dc2c1039e32d413c85e700f502be402830f0cca18d430e407b8a160f4403d843e81232c3c0658b6904ce32840e78cb5154634a40fd8b0d023a02bc04887f30fc60f5c4008d3b1a86268c0b040918196073c65a88050196099c650811d039e32d45518d2903f62c340bd80cb023a03145868a45004a1d0c0f381cf196a16741388ae712fe1b9c1d981df10a22c44048850b162629e44408af682f734ec6a189a302c218143a1832482c3058c50a80af0436084c07f810311a61d0c0b080af0436084c07f810303de07b4392862b0f061aac3c08001105d058634a85a1107e227416a88ab084207842ee86670ba2136c4da82cd121e0f12062cb0d04ce32841d580c504be0c6c14f8538823b032c0e78cb5154634a40fd8b0d0726058c5228d3b1a8628543c0897f0d5626bc428881503be2c4400e801904ea142c16e89b5123a13f445583d50699040628580c109f901363db84210099032e35f81630ffe021a048cb0f15ea108c31440878dc21d0c1388b0e80e72b1c588405f85aa013640486ca80732c440ef880c805f2c4c4188a2f1075009634d80c30e521a6c26c84e1161a0094026810109c2136434d8729009a00944e38b0d12d6060c589802f098e00e44bf858b00be032c043888b00e5021e394861f0d36009458689c712d6060c27084d9009a00e44bf84c70b16024454f80868203058c1898a5b0d7d032e30f86530c7a1f8c58740918c9e18f43f18b0e810f1ca44e3896b162625fc1fb861f1006047404385f7161d021e4e3856b144d01ce325845e80bf25fc30f8aa50b42268c44e8b0f108e0d3c3f185bd0b960c32026c5a3020203f44d18055010e0d945528794805f060c01e8601005e040407e89a3010e0242012c72909be1a6c01288050022069400684d909c2017c4e38d2903f62c343a183ad05560ac415781630f8a2a643518a9f0bce1afc58782670f3a2a1c358856f194234ec0268d4301fe08ec50a807306ca0dac6a68d4f0032007435d84cb03a62134141874d03ba1d4c16e85ff02c20e1c1c5837f144e2c7c5888acb159a032c0bd81c10ec61bfc4a784cf16411d8e43b87fd11ba208a1d6c729100a271c1d68aa5134621143b5884d147e11c43b14a3f8d36004426c84e109be2c343a187c515320d9458780950842) (ReplayFast.packedGroup 6 0x3aa413d82930ac625ec79b87c10d8a3c4c1458517022e18344af84bd019d045e54f8b0f162629e44db802f08c6362c71d8ca10c421c0405385d10862262c1298117003200744da834305ba09ca142c3090a520d8454f86b1162629e44bf8781100a181c57587010b8a0a143b78771095e20ac2564701962626dc2fa8701101d21be5898b0f161a1fb446743a3961a161c3f683a303560dda19cc5cb067121b66a786bb0e1a17fa42fcb13136e2bb242ac9b715d91ba63748b0c90a700cc2ac47158e2a2c421c6c68505260e32428ca3113d520de54284e8905f26344de89bf10fa066a416cf130d89209e1818685138a224448f881992f6202e7898f370d8a1f021c6c27b07191b1678f83db0d890cce43283328ffb06ac0cd4291896e0a422c4ca810f290b361f88a3d0599143e2878588859b28dc1f84259996a11720e7c1cf1afe32846c9892704b20b343fe424d846e02f41264809816214da401c61310ed12261df84888b9b18342e642df818e0b7a3b1cd3b19422c34694804105f91c6e49384b68d033c4c14788010a3a09b41ed8680871b3c7c1c642fd93fe1c6c17e46358ec63a52187caa30da20c3a190caa50d620c821f7c6b1030a0bc2070c0e107dd0bf6650863513fd0a8e17e8533054518d634a845d0c6a02dc21847539c9e1d4a400c3db0ab51ff6218845c8fdf1ac455285a1100a0c823f5c1e114c91d462cc875083bb13ac0ee47e58d9e0b9232dc65b16291f8612880e487db0ffc20083ec855f2a742d08207100a0aba3eeca7907c116ce4bd8f3f0b651f6e42384ae87db0fb4131479995c21e620cfca7b033d08562e382148c7b202c4d2863c8f9709bc49343bb8ece0eea34cc3610d32111e79f84468f933cdc20f47c5895e1a1c3d647c1883e1a623cec95d1d951a661ad8698871b25ec1ed838c87570eac3b3839a8f3325dc3f7886c8cb72c4c3c5865b0f3202b40c4823704261fcc4674799962626dc3c5865b161a29ec25c4789895e13d21c6c5630b650e0e7468b1110c22b7475a8eb70d7a145c1c6838302d91d06551859c85231a141ca88910ab225ec148855b0b651a6600a826c8167073c3a080b28573155c3428863057116ce28e8f370b6609b2340c819002916ce22380148a8f3c4c2a345659c9e115c2a9428b9d7e0a2a147c28f1e51156e3f585648a8f1fac79445459d5e3b1229dcead0ab5116e22d85468017002c2a3453788b6151228ecf5f0a6d0d6e7af853a802b3d7c1ad4011802a004216bc6a105ad13863ea87888993271c34c4135826a066a007c00f1629003600684c8890318442d940bb81761382041c3010d010206041808084471474111444f91ba1202137c44f04dd0bfe14b82fe889f099c2274795953a29a2059c0b31429185e30b85a48efb0e542ac44879c76121a16ac8b105a9017e4bf805e8d7f282c4ff4657902a195c0cd44298b061df20b2c89f02ca10a216acb130ad61afc16a4601941a228a029c0530c010936047824c8d5f38ec727845712d9121e72188f4887f0d5424343d3962616ac5888835158625d453c840307c210fa0dfc687037d09061e98240876b2b8c1da42238906088a2cbcb1315861f6c2b5859682eb2b0c0ba89f48c3f105c40645558a161aba2a7c99912e2259a293cea10a4e3ab42a7861f0aa919ee665867b199110362b589ed0d3a23e4206415787fa055a3c5cae70fc6184c3b4458f9c9e1f442c7478986d22b5216bc2d711460f54524477d8cf60c6a3b4c6e10fb906be4c981ae8ec7391472b87988ea7115c3b442cd9b420b346cf458f88ae18ca230c46110bd146e5888e8d0066146a1dac97d07690a163dc8284857322447af82b8823f235c2c7811e80a30c0c3e0400f80a2003a39aca79005d06fe56581be8e5707940cd47298bb6066a1dec3bd0bcd1c961e28e9486fb350c1be470b8146029c2e1445f95ce117a20dc65508350d4658989b706a11c0656985e48837106c0d146e7946a155224fcb13106a127a25bce43096d035650383bc81a7035406944b78a7a16221d1c4b716190a8e15183a30a7112de34f84b687c32c4c56188dd03be100c1f0464b9026192a364cb150a160fdc27d46bf8d3a235a069c0d30c851aae16784768d37172c0fb469987ee279458942df86120e8c16f425b8b0a096a349c84701b10c9e54e83268d03140c27984e68ca703946bb84588c9f390c287464b83362054424857080e70fcc56180728bef14b42fb444b9c8a112a320c8df09c518f65728a9b11a118d622e89ff02422222315c3f306e118a67978a471e611186750846083bb099c0ee8d28838334ec0e045898c66162430fc8531cad18763f987e104150b8e171819a8c13105c1b046058d3e2c4a25bcb0d151612da133c267142a1cac47480408bef031c11b82088bcf2c3c23189268bcb0fcc20243838606074c4ff437d942a1d040e741c793fe1d0422e4061944201843e441c5838a0df41c181c6862f142c14183168bbb1fb446745bd8afe0bca126c05b049916de45a86548b4f20d44ba888282032c54180810109ee13ea2cec99b0d01120630684808b272c3c2eb8ac30409150e1a78038839f073c50a872b11d228e20e0c1771a861cac0ee8d291471019e2a181c0802300441aa806707ca0fcc462404d8f720132059c1770165162673989428aab39cc4dd45519ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc017897f10361fd40198ea1002e272c13a862b07fa26d42e189590ba2362c224803508fa27fc7218e8d095e01442878395097a1e740ed412f825e2c4c5728ae112ba2584165412f9d963c7c6da8e3b194213ac40483470a422c4c4db8a9d072234a45878a79005e25fc40d87f507b63c3479f80290a6200d43588e8d0e020e5405381e1057210c465a812e825736d471d8ca109d600a42988b13136e29e41ef85491aea20241a380b10fe62c3c017897f10361fd4067830100662a7420783db1e1a2b945708ea11e7e08dc2fb8615116e104c76580c3058e3c7c0ba8e8d07221c84694870104ce029c2e28155086232d451d826f0a4204aa0bacb13136e05d2163c1c9139508a65898a7912fe22f441a857d07c100d658989b714f200a45728ae112fe14c458788bd0b4e20d456185fd0a2627d42be822f0d721a5c1f086d7058e00d4306841315922814114411584fe04520afc8d502bd076e34288911e1a155c4318b13123e3c4c147880103b61a62165c6b1153e26dc53c87010ba207944c58207030a1c42163c9b70bae2b0c4fa86d70dd624fc46442ad877a126c24e8d290f95045653c81150dc61d22154c31f062e0aa404242918bbe1ee43d6424f841208f41904029961e00a430987e30ed1078e56886b10ffe1eca0c0cf0d071a2c4a0aacd7508b100e627f860309120efc247820680532c3c589897f00522c343f6858706720e8a014cb13005214ac249402980722c4c0148a990192030c05e88590a22158424940498fe62c4440685d70a46236c0ef84af009100a60148e4f08ae36d471d8b0f08c632842758d8b08b60d1c2a9803912fe0ca465a8b1310363b2c78680cf06020484750803309260d846ba8f1f01620f6c4db8a9d01ca28ec49c8ab30aae218c2b1818116260d8454e89b712fe05fc2a487f314f208dc34188b70826030c39e856107d626844cb8ad3030627b43c285d108fa26a446484af02aa19ba0c0c1dd0dde35fc3b184490606390c243816d0a4e1184435881882b3219411b8614819f25fc5898b1107a615f456d4039961e2c4c01c8252813b3a8401983b080732a54589809d0502033c01c8b11061214b41b0412184fe204c27f8656819f2154589409d80723a340148e4f08ae36d471d8d8b194213ac587846308b60d1c2a9839516220c242968f0d16263a840198557013a05fc1b08f1f07b6078c067852d013a05fc09087f30a910486296803916220c2404e836116261ac430381591085033e65a85f703ba35d436885090ca635fc3b18a3b08920c0c357848702da1a1474a85170a3221ac13d828b12f6156c405409d90aa2c4a01ccb130a5a078c0c080390fe6152201ccb13136e263434588ab106a29e449a85fd161e2b0c2eb813d091e12ba014c0cf161e02741278121019e2c4c587809d049e00a401c4121962620d43ee8802805314b42888311059610444e384e500520cd42a1409d819e263458785d7013a2c343f685cd135204820afc98d16262b0c41a8a790bfa20bc2e98616825f09bc38d412b924e0a4204ec12b162600e40678b0f10aa14ac0bf82c7013904ae54a803980722c4a090cb0d0136161c54082e2823b332c66481210cea222201cc0cf161e00e408e809d906a2b0c4c685d714f217f421786030ff220bc34b875f13ee1f0c27a403990aa2c3c0678ac3131a175c06486130c22183429583d104a61ac430a817f047a176440e869703be00e40cd889306020dec1b085730c721adc2fe809d0e02046c1a1411d819e2c3c42a811d0bda2c342948835158626342eb8a79136e17f421785a7072609fc48886b103be224c0b785f5155e195408d812f0ee61ec208ec52906220ab41e38835131a175c064861312be0e6c2f885f311260cd4586811d0c2a04ac56986b10236230204eca79106a0f8424f883b1402027208bca310985033e5898b0f10be033c08b8b1102c2094c3c8840107fe256209cc7c1123e20b208bc52b10bd033e5898b0f1622217c06783e91b6a045c1298d7502fe32d4295815f0192104c341823d06020d847868ecb16223a346c58ca109d6118c22d8e3b068e02c40728a3b0a420e540ee8d7f089212dc429886307b63c7c2b186110c1a15cc0198e4302721efc7508763104d04e6306861112fe29e413f84030e2e20541e6882b0ae206ac40b883b1242241c49181390c4d057e587885f019e0fa4129852b02fe15243f9897f12ca105c358836102b3105c4bf8b0f14f22a7c4db88d90c4200bc38086e30caa174431f81f70ce612bc415815902be20ec4c48acd119217943c241179626217c0678b0f04a605fc4bf860715d614ac2a7884f12ce26943588361100a29e43c08a9f136e1c0408b85d10b8a199c2b784670fd21fc40f48771095e0d64415841c87d30e4c5874293823a0cbc3ea428592fe06c419c83eb00aa1b6a067c85f161e14a4067828502c22c4a142c95104a62c4a10ec529163e0fa41d2821d09b909ce2c186210b9220f2129c5dd1619045e58984e3030629e456988ff0b85033e42f8b1116260c24294836107b63c7c019897f1e1a2c3c2318ca109d6362c22d8e8d1c7629e443789b7005e1ac413f8a9f02fe05846da828512220d1c65a83f5018e34ec0ee85d911b21efc6ba85090ca61b8c69481cf0ec628ec3258e43096e0c0c2908ea10d0a27141ca8e950aae) (ReplayFast.packedGroup 6 0x36d45878029162a079c65084eb1aea02c40728a3b1d1a1abc15c8ea108ae393c71d8809068e154c49c8ab30066155c2318d8b16d21d0c1fb827500e63c3401784190582170c57a827b086234a401281b50fe6117424381d306063a540b68ea9013a145c2ad828b1e260a3c79b87c11e66147c139820102563b2a024cab9045234a401284871d2a3aa404e8f1f07b63a8402a84571c9e36d471d8ca109d600a458a8d7510120d1c2a98b0f03ce02c40728a3b12722acc2ab84631b162da43a18f0d04f6158c4bd8f370f821b14789828b0a2e05b4181845d19963324218815f0cfe1c2c3548abf009108a60148a79161e25fc02689b7153a1d0c2c38097058217c411f82e313ae2ab436c8a2706960862080cb1509fe04020f4ca8d03d108760b784a1018105be21c843709f904a60b784d680ab00a402a81e71629015e217852e80ab04a402a8b0f00ad04ae06383d71a7504a65878029025201543a1812b022a2a7c2eb898d16262b0c41a8a790dae15dc4db85fd0cde169c2d2893f02be0d643f48ab08357078412c415f8d622b3440385fe8257015458782288253015458a8b0f0a16033c09483010fcd04a658980cf04520dec36b40bb8b0e1fb454086d101750456570892c80af204c0af405580aa00a45b48b1480ab01541c98b0e80ab01545898b0f1026015c08a4055962601547658129196a015c0148b151d1a36d471d8ca109d635d44048347161e079c05880e5147614841ca84631b163cfc53c819f0e9234a40128e43096e021449b83030ec611743898ccb19921aa433a805e80ab2c4c0148b15025232d402b8b1112fe3a346da8e3b194213ac6ba8809068e2c3c0f380b101ca28ec29083951d4200cc2ab8d8b1e7e29e409580c70c9a0f4418081ed03de1d0c28582830552231439384e7034a015436d809503a206ac4b0895d0c3607fa095c19f136e1d240128e43096e34a458784631c7632840c0802f1d523a5449b83030ec6117438986a9086104a658a87810201021658882b910a63a3474a809d052a3a8448f8f0d0d022c4a02bcb1300ae2c3c0148b1503de204c04283eb034a114c38b4085962a00a40f681ef0556015c5898b0f10262c4453c897f04fe02140d2805501861b6c3fe4085857a066400082570e2e0d54217405792fe2c3c5898057161a161c3f683390745015e5888b150052079c358817f16260c045b4897f03da07bc1558b0f0e8629e44db827f153e0b2c0178057010a0ffc1f5886500aa1b6c0d58717155a0a1431087f30caa08342b685db025d021658a8b11005207bc0f68b1314f20b2c0808cb500663a847468e3b194213ac6ba8809161e079c05880e50a9a0e4c6da8a3b0a420e542ab8f0d16d225fc1718025096e0ae413d83db00ae3c7c2b18e4302fe118c1558d8b010604a425584a7092e1d8c18189c51d2a02744bd8f370f821b14789891f1d96021406383a5073a1a8c58f412996222c54041802903de07b45898a79059604041e88cb500663a847468e3b194213ac6ba8809161e079c05880e50a9a0e4c6da8a3b0a420e542ab8f0d16d225fc1718025096e0ae413d83db00ae3c7c2b18e431a5205fc23182ab1b1611dc241847b043a11ec2418f1f1b6a3c345898ea11d1a2c44095812908ba0c0c4e28e95013a25ec79b87c10d8a3c4c48f8ecb010a031c1ce88b307ad08763b18303138a3a5404e897b1e6e1f043628f13123e3b2c04280c7073a1a8c10e84a5047609aa080cb0f162629e44db802f0052079c3a1860715d6201432a856f0ada15ac2f0883b105607fa02bc029161e0e4c0bf830103da07bc1558b6907ee142c25182830e461b2423d87e70922040419686a30186015a171cb0f0b0e1fb411f833910cd0b2e0d2843f085d0ae675080330d09080e11e822d0182080a156c9c7141d09ce750851a805300a458a423f951620ac21542398bae284a08ecca10239076e2e886750c7d0476156811d0779072e06488ea806b08dc209402980522b9c01a41758d622a9439c413992ae0e1a097c56b101e288c56981ca8137142c047823e80a317e430b4035806a2c3c028802916262984374403580a200a42988b0f162600d454c80c3017a0fac3c88319101900d65878b13024200d2024cabb05a100d60ba8cb516262c3c014853100a2026c1ed8f1f02fe1524024803306023a846da8e3b194213ac6ba8809068e02c40728a3b0a42118c6c58f0d0fe625fc52a8a6114ba2b845728035005e3a341ca855703b61a0c30a81dd07421ac46bf8655025e112405385d11c8612dc21889a903ee1a140be84af04f60c0c4158563138a20ec74a8185013a262c4bd89611e6e3b2c09c41db80522b945708a5d14aa2c4c4bf8531161e032406180bd04e60fac0c185f50ba22bd44d4898b095e061441584b482eb2c4c58780290a62014404d817f0a92012418087f312fe181c57585c50d6204be52c8700825708e41e7409b87ee0d844e5861e80a32c3c0288b0d01361fb42c38a8112fe10b419c84ff071e12e2028cb1300a204845874051953a00a44bf8ea11b6a14c45878ca109d62c4c0678a79136e206c207803306020f7c2a487f31aea02c409581dd02aa28ec0978db51c76328427580290a622c4c4db8a7907be15246ba8809068e2c3c05880cf060204ac0ee81551476148469d8a9d072234a40208d7f09fe)) (q (ReplayFast.packedGroup 6 0x8ec11b81fd02220234084809502762b4c28584a5119616c451281330bfe06f41ec8599069904ee09d822906d504263a18a9f03e2113c0d185990d260b82070c1650c62042407041658e862c442eb816b07ca2c34014813d0fe6084c43983de828f00a458885d707ca2a7c4398a6c828b0e841cf807e82770dac1b28389109a04ec32a838503aa1c7209dc5990276191204ccb110bae2c541888b0d152a1ac4063852d153e0b7c30a823702d22b84572896101321d840b28a03095d026658885d702d6134435880c70222026437285d91495026611b83c90d622a7c1d0824b0346051c2dd814515a6025404c836a82d32c442eb816b0da61b942ec8a4d06362c4a0b2c29d162502ae0558b14829321040b24099928e250404c40af91361cb204ccb1305a2052404c40ab953e2c4435880ab0da21fb404b860712f2186431e831d15b208e40d583bf03be066c534846f0dea0fc416684788157084440280ab015e04a63b0835681572c44055861911b6081c4bc8607153e2c4c38b86d50b36253c1388b13158626dc58688050d622a7c2eb83130e5a1ce40d18597039a05cc1648a8314220e8c0d640fb9622175c58989b70b2e261c5888b13158626dc0d1859710661db449e840a815f2c4c14782070e2e166c24040ab9622084409480ab151e20e405780fb0d5a081a07dcb0d0c0e2c444bc80fb062220e457085a10c7a02ac40286b1153e175c2da817515261d140a382af0cda1bfc34786fb09a205a41ae89470aa90abe56c87f3151102be57085a10c7a181c4028a9f1622175c0578207055e2a4c3a28169157a01721d1c58b0c7505a63488981033504a6588897901562a7c2eb85a103c20e8c0d18841115205a409443a38b42181c40286b1153e1c0c18989ef11510c6e4db829d1041084658882110a6214b4303897913210c4e33485950636037c39c4211862608445868b11152a239a1cacb131e1a0f6c1ca42118422067c5894313833e2c4a108c3b1162225e458686070746079c54f85d7162626dc1198a99116e01b418986b1104a08443f98ad900fe16a4336859711f2203a1d8cb11076225e458686070a221b7c07d884d082e2a6404980f906c90ec654a8b0c874b1a9c51443a38c0e0e8c0cf8b1287472c340f3801713460c140f383fd12b10e7e37285d8844b2c3453d86d104490e7622b86e6866b00cc19a42c1957e0b021bec7ed0d3e0df211acd8b04690e562b185b287230c04364437d8e0e106a0bbc1c102ee0df21c7cf39083d0d6e79b835a85df3cdc177438d9e6e111a1c0cf130a3d0dc6722853c86973cfc28e4343872a14ea19ccab30aad0cd62a88558865f0f1474b4235846a1d4a0f1c75d03c50cb61cf83ba86532e441f640818a4a0202160cae1058106062958180816702cc587431f93be2c3a0e5c61303950b7e3ff8910838f14b416f417d838e05f2004cae500110c7653f87988107020c58a430985121592040c23b01010b8e06382ca80132a84004409b87ee142c18083f90885003618089cb06e20ff40e4800d065e026a03ac317110a26b4163400593fe007435d800500e90126024896885971d9c2d642c1930629dc25942bd8a6214ac29688e315522904484429d96222b0c4f8401183de07b400842198aea164410c40118332004414e42a98a560d820c0c3f703010a3e5888ac311b62772146caa3040e1b5208ecd75194234a41338d7f161a0474587428584be069406d426b802e056212ccb1112f2134c38a87c6848f104c2a487f3040108a62458380840325e458785d7103a2b6403f828c83ef132c4ff40c9818e03244ec41f5961a2c4453d8ac303e904ae3f6812a83eb2c442eb824703ea0b4a08acb0d0fda04520d5c57b0bd5060614d8ace80a7030c02940759a52328422e8101196a01d40d1412b8e7e160447d41158db21be202ac7ed0b0e25fc19c402980520e4c5874049812a2b7a014c04900522c5408a8743161e015432c8b130ff6201c3528aa30f6e106453c8abf15760c74350860f0e32275c04c411580aa01243a08049161e00a458a81e70e862b441484101994206aa059c5d10ef501265898049161e2c343f6858712fe0ce41d1404980522c3c3a1804902022c4a042c6950fd50126750805508ae393c6da8e3b194213ac0148b151aea20241a38553161e079c05880e5147624e45598b110066155c74686af16d225fc18080491e7e1d0c5898a79103626dc2498795010a2c4c4db8a79009201543ca8029162a2da44bf881b03ce2c3c0268db5194213ac6ba80b101ca28ec74686af1e7e115c7278e3b10120d1c2a9893915661d0c11b87130d52189405985d1196a07dc37b85e9004a0452042c1dd0dc6058c24380851d2a3b2c75483c912ba25840c084bd0a1607fc30d81e5012a17d41b2843300e502ce11b8029162a2da44bf80551036079c53c8b0f009a36d465084eb1aea02c40728a3b1d1a1abc22b8e4f1c7620241a3855312722acc3a18625016e174421881f7016617a40b18115818e121c7658084809300a4587874300922c4c080c1150bae25fc5618a79117a1a2c02684f90aba13d42be862f115e1fa434b81df0dae25142468ae513e501265898101196a015454e8b111b6a2c3c0148b1503ce32842758d750162039451d8e8d0d5e0ae4750803312fe29e44db804d103601241ed8b1100aa) (q (ReplayFast.packedGroup 6 0xc0c22e87351205020665084eb1a52099c2848537002205546da8a3b06123c345898a9d161a010c65a80331d42118c69d804101e23a34472812f002200cc7508ca109d634a413385090a6e0c040aa8db514760c2469d80f11d1a23940208b1307b63c340218cb508c600a42858d75023a163c15c827b021e05141f98073080e0bd41fe81ef1b160b8c3b18ecb010105160878ae10a16038458989b7153a004427f8a790bea0b540d485990c620b5c50d8a0d108e265c04a809309d21f12097cf1f1572132c0b289270b1e0ae413d8147013a22440848ecb06062a546c58d750ec50206181889102120202087c493162503c600880e1162609fc35889b7153a175c4bc8ac30a7e2ab402d8ae10092021c0578a0513e902be4db8a9d101e0bc44648997117618c2043ca27141e28ac51688c901b2065c1e540498a7e2ab44bc83010052142c0248331080a2b1c0f681ef07f610cc14282e3142e237404a87cc8093142c29f8aad12f20c0401484fd04fa10cc4e5844303da07bc0d2828505c6077c0248a1680b709fc29f8aad158625e42eb86b1136e2a7400880290da600e414686e5018e16b40d887610596106415281ed058e08240a287788087010c0cf8b12809f03f41bb404380b62ba458a804300522c340088075153a2c4c58a8011060226dc30386b1100a0784575812f0e0207c43bc40439626016c5708b0d0086004458a830100b62ba454e89a30c7a2b8420a8b0d0a16013c007826b0e86079c3588805036e1b7a027c9a3153a2b840b4807a8087021c4d18a9d00222c5418089b70c7a181c35881e1108a010c38980f10d5222fc3bc4043953a211436f85a103c2201435889a3136e18f430380af02ea26cc087877913da06e45698acb0fb21bfc16e8665009e0254021408793462a74570863d0c0e01ec35888050b422114078818d0e5d0206754814880b72c345898b15136e18f4303801100522a744d185bf0da624043728a77010e055c4b3897301021a1c02d8ab90d62201438986a90af20fc44b74081962626dc2df86d31202181c4d18a770c7a03c202dc05b135a0f4411b809f0602142c258831701020c2c3f3892b038a06640ae81c282af08dc29680c70b5a17dc45b81ed0ecd03f63b0869a81e32a742d08178810f29dc4d18a9d162a0c044db863d0c0e00a4358880503c21684397818b0dca0c04014850b02d20f444d68885062e0c2c141892b03320d94220815701e203f41588086831705e40e3896712e615e4335874b025e19920bcc80514a210543b085e111e6299c33241698c7a1b7c528841514361d842f088f282cb35d406a414990c203ca0a1c9b7120216fc53b81bf0ed903ce2ad85470285026678f839480df218c04c406b92fe2bac03540438052268c2d0876b107e1384426837905ba0d9c17b804301e601ba0a3cb131e1a0f6c2ad897b02870d2c1c6801504da2ba4130413d936e14fc01c413b88961c9206dc28f01b504ce58889790bae2b0c1f3816b14be080204cc68511220e52046c9b71625005e0ca81a10a910046588897900221b4454f8097011a237400b408d811a00443f685cd162102360088b110d9e1ab44334017802e06ac0ef401180222c4a00bc95b0c22131a008c28f04fe2ab43588b11158626dc4bc8a9f0bae00445688009130a24bc49989131452005c0464011851e2c444db8b15002214c4296803880230a3c5888a9f002223741038a74802f28ac4f4401196222c5400b89790bae0f9c147827f155a02644b4818b158605ac37d89b7161a00a44d6896501c22b844648895002204ec0a3861481332c541888029002e0a6458885d7158625e40b586fd07ce0a3c13f8aad0d6226dc58689ad153e038404c801104be080413b82570fd2136412484fd012a250450b8579040e24c2046cb111586175c4c2892f11aa26dc54f82c100fe23241d286608073180c4114017962a2c4404680170a6200e2055c59914ae191200bcb1301c22c444bc8a9f0bae26dc561828f04fe2ab400b87430832203446e81df051a081c2cf836f15c2253c53489b3114205242db813d034613d43f489e30285005e0468a9f051e2c440b288dd040e1ac458a827f155a27640ef81a5051a253c58680ab0b3e198c45b81691e1a3c7c30a85d712f22b0c0a48ea1194213ac69482670a1214dc09986531b6a28ec1848d8b01c23b2c65a8e8b1aea073c2c7834310c60e5444886851d6e0b1400b4169962a0724182416596220234147827f155a2b0c4bc8b0d0bae0f9c4b486fb02d604ec30a81478bae25e413f8aad028a195456189b70402176437283df0cc6278c2cf8788827703844cb86b1153e005e5a880bd158626dc123820107be20943f480170af104ce5898b11161a2c5404680e10d622a7c13f890b01932c445618a990192024c061823303ce072c4bc85d707ce25a40b583d5132e2b0c4db88b7048e08040bc83df0fd21e0c2bc408d96220234088c8dd11b625741038909162502365888979011904267278634811b2c440468ac3162503864d0865c811b2c545868a950a5a023458885d709a21ac448b8915064e1d542cc82df05a61d0c0f9408d811a26dc589408d962a00a41e48311161a2a54063852d1622175c04c81ed03de1d9c196839b0752051c5708ae512ae258407087431622175c0b584d100521ac454f823d045a) (ReplayFast.packedGroup 6 0x1c1518ecb0a56113404f817f090a1aac0248091000a3c32048c41908462142002cf1f017a2c3c2318d75194207740498d8b0c92249c27580b108b209a4746858f057222444bd83db10120a242b28e4f0fa201bc14a85630066001c2958d3b1a52010475080050606042475488610cf23ccc3e482ef002a09b2024c00702fe00a41fc809110ca1a8a01ec1ed03de2c34003817f0a5600a4242853f007a139c355833701a10036587827f07b600a400382a31d9614ac18080e11b6a00cc55284631aea3a847868863019a2c3c003817f0a921fcc1608301089a14fc202804914be0cc456c87d900190336746858f057222442ad83611e3e00b455c897b06b609b400a87c91e6619e44308ea902120c0c08081f6817b2c3c1c980cd017a2c4a06fc50b15a62c3c58885d712f20a3c5618647103a210434b8aad0402102c4e689db05e103563208278817b142c56980e1161a001c0bf8b0f1622175c4bc86b10a5600a4242827f051e26dc56180bd152e21444528a5f03de13640f68a2d14561aac068827906aa23740ef84d3040e080410c87e90fe2123407d40cd96262c34003817f161e2c442eb89790a5600a4242828f158602f40f781ed007a1aac064c27911be019201ecb0f1586175c3a1857703da07bc13f8aad136e2c34003817f12f22a94358852b005212141ff83f707d621941428ab9007a23742138a4d14221de43f9820d0ea101965878b111586175c3a18577051e09fc5568979000e034413c835511ba077c142820700ca086412c84fc817b2c3c147827f155a2c4456189b701c22c34003817f0bae25e455286b10a5600a424285490fe618ec56c881d00fe0b04099858b030a1e8c34e860903be033454b87790b3e1e8456586710ce61ef2049c007161e14ac586839303ce08cc54c88b701860fac3c88007161e14ac11988b71532030c1f581e712a2038455286b1063203245894091800e125410e408b82ee1432008c0110e5d0206799826d071e0052003c007161d01d606a85e680df3a840198086800f0e4c003406d896e0156786877d00dd004e4db8b11158626c4169401181be190a007c1ef017a0822006c185144d001e0098b13001e00243588a9f162a204c0088029136e09fc01c81c700862ba4570800d13561cdc316891b155a081c5158a2d030a0eb43a483590d0e27a40034013961a067c589400793a6273c3fd800705f61d2c579400d935a221418582c7001a004c4324043936e2b443828823081204d442489d1121900e6409827f136e1ac454f8b1515a20c9c42582bd0dda16642cf84ef145e15ac4e889d713b619542e883df103a1b0c27a400f801e1b3c01c8055077d00e600786d10b11003e58a804308c600446da800f0072249c0128d7500522c344d683d1060232846948267196a09bc3248ccb199219ec0938d8b0cea024c28885150f1a022c426801d01aa2a7c0208d3b02e60934048814102b60ab458940399626003c0088301161a00a407080391996332433d802d0cfa19fc33a850b00ea1f9c2b58ae906f6050a01ccb131b6a32842758d2904ce14246ba806708b228ec065800f161a010c65a822700722ba42494039962609fc07086b1153a26dc7868d75005200440e38ecb05da010c65a80331d42118c6da80751e3e00e4014807507a20c040f38233012601b43c681cb116e209442682db0a92289c08387f3146225fc0ed84290ef100e66c582fd06060dc419c8863028e224415c86331d1a175c4bc8ac30a7e04f452f8ae113ea242c464899712d100b66658cc90cea19ec54e89b71572283c4f68903109a2b4c1ba401f953a2c4c55c89b71996332433d84310cfa19fc33a840c801f003c57484931625003e7868e4f002232842758d2904ce142429b8b0d008632d40198ea108c636d40aa8a3b0612007c05380b70862089c0078f1f01021f4404380e91d4200440198ca109d634a413385090a6e0c040aa8db514760c242318043196a007c05b80a70862020472787d1010e003c78f85d101c22c4c13f89b71e1a2a7458689790a7e2ab4016827f0a7e2ab40088029018e04442d681e5054a0a7c38b820704be167c3318614805b3b2c01c8ae110c6051c44882b9005a016c1818d750202362c049851105ea0cc41b440e99d1a163c15c827b028e224404e8ecb02122a541818d8b1aea05f2043c457067102066948ca1044e047202dce4f12920e72016ca27145628b4464819706c5003e0218cb51a52328400f80b7014e10c411381b509d6099c2848537002205546da8a3b06122c4c13f83db1e1a393c58680331d42118c13a8049001e074c7468d3b1aea047447282870b1e042415c8ea904f60274079886105163b2c28b8a950469007e65084eb1a52099c284853700220c040aa8db514760c24589827f1e1a2a745868043196a00cc75084630052020411b817302ae3b2c6ba800f1e3e2ae400f8b1304fe020400780e10d6226dc54e85d712f22b0c29f805b155a2b8404380af140a27d200fce8d11ca218c0a388910572163c4938025039e09bc30a8d8b1992049c48180eb01d2007c016400f961a05cc6ba80290022055c7658ca109d634a413385090a6e0c040aa8db514760c2458989b707b63c340218cb500663a8423182750a1601240078e8d04d623940f3816310c6362c2c782b9112203cc4308ea90212)))) (q (q (ReplayFast.packedGroup 6 0x1040c4805300420a8412f85490fe6060c01a806a807b32d422e830300b6252415c889112f600f44db8007161a14ac45287f3161e060c0d989790bae14fc5268523033500f674689f91d52218433c8f330f920bbc00a826c804300342858f1f16260f6c7868029161a00140038b0f0f16062400f81571d9636d465084eb1aea02c4694826700ce116451d851108c6362c3248927019614ac02083b91c9e1f4403788630ac6121454e809f00662e1428385031d4211dc0168021000e00a45868b0f000a1e2c29580410772007c006851108c636d46ba8ca11a52099c6c58649124e1d0c0f6803c8043012465a845d0606016c15c889112f6008474681091d52218433c8f330f920bbc00a826c8043001c19180208093001c24c8189005208ac34187df018203dc07c80ed075e0db41f1884d05f2278200fcb13001a14446c5850b15a6001c0148b0d000a2c3c3c581890a563a8458885d7158608dc0298041116e2a7400f82a1059e097c2a487f3103a037c3cf86b302e1007e6da8ca109d635d40588d2904ce019c22c8a3b161e118c324892701963a2c0038029161a14ac02083b90b1e0d0c0c48485153a08dc5898b111586175c4bc828f07b63c3478f89b708ee22944288a5f003e00841aa84d3048e08043a187f30fe217a40638ecb10c6158c02480070052121458789a30c7a0fc420a81e8809332d422e830302123aa42a2889112f60d6c13680150f923ccc33c88611d6a1af415f81a6801b001c0148b0d000a2c3c3c5852b001a0ee4020c00708020ffc295802900a62bc2006c007008211c400680070a5600a402082a1054e097c18a4041801a00145868007005201043a181e7004a07bc0f6803d00a60faa020c007001a00c41ff8401000e2c3458780050f1614ac0ac403d80522c3c002878b1b6a32842758d75016234a413384591476019c2b28e4f0fa201bc6c58007161a12142958113162626dc0c48a9d014a3c7c019830107b63c342318ea108ee0244218815700a62bc4765825d03d6218c068884d0ac63a342c782b9112225ec01e80071346170406c865f13cd00f665a845d0606042475488610cf23ccc3e482ef002a09b2018c0070a560c52006cb13161e00143c58007031214ac0148b11001a0a9c150825f006a00c42388640801b001c0028b0f0f1600a45868b13001a07bc01e805307d500f60028b0f0f1600345888ac30bae25e40038029161a12140c4852b019211da018cb0f16222b0c2eb897902d613444788200801b001c0c48029161a12142958b0f16222b0c2eb8979001a0ffc2008158801b2c4406a8476800b001c2958b13000a2c3c35887ed001a1d0c059803115a6142c4db804080632c3c00287ed001a1d0c059859316220c0401883f309f600f2018cb0f000a1fb4006874301661a7c40e85cb006100f64e386b1000e1b4454f8a7b025615ac264873b084a20ea018c6cf0ae61a7c53d84bf061e15aa006c005000e00c40248183138e0ffc200850b15a62c3c3f68007154a00f453781b10c1a172c07e865510ca1dfc00680d3049d012601889b7000a2c3c2858ad30fda1a7c40e85d10d6201063688a9f14f604ac407403d8d9e04342b9884705c900c658780050b262c44180869f0fda179440e85d10b96001c55286cf0ae60d843f28847061e283a008c3ff080211cc1994005961e0e4c5898b0d0052001c002852b153e05fc018850b0a0e140c2888ad30d6212143238a97109a059c5198011013e0f444d6803d07fe100423483eb10ca22dc04786a3047a0b9c44684c5112e0b62008cb0f04fe2b4c3588a97161a00a4003829b0a562a7c0bf848516220a3c4bc85d7155a26b40088b0f04fe0a3c5568b111586175c4bc8a2b136e2c34003817f0a56008413c835511ba077c2698207040208643f487f10d8615ac0af848c802311dc1ff840109b20fac43281b10022036a01ec029135a0f4404f800702fe141c281829b090a0bfc23b85ef04be152410b84a51276030444683af07c6039c077820880632c4c587839300620c0400280070a562c3401489ad007a0ffc1f5825f0fee023c149403d805226b418082ff088500c65878b110bae25e41478b0d0052001c002852b153e05fc358827f155a00c41ff8401135a21941f581b10e2e0a14008403196222c3c56185d712f22c34003817f0052001414d852b090a11dc13c88df0c820192008c549041218ec11e80bf0f0d00165878393000900363ff87e3154a1ac41a78647108e210412a86550b9616640718010800b2c4c01480bd000e0a8c765800d0a162b4c6da8301154a1ac4587827f136e191c428884d108e2ab4018874309b207bc0f682cf03d6097c0d281ff000a172c13f80e10d6225e40ef87f9084e2b840574005800a3c32018cb0f04fe00343588aa50c8e211c5568ad30a1626dc4288029017a001c1518ecb01c22c340bf8db50a5615243f982c107de2b647868004801b2c4c01480bd000e0a8c7658b0f0602113465084eb1aea02c40ee84591012118c0498d8b0c9209a414485651b6a249c72787d100de2a9469d8d2900822c3400681ef007a01241fb83eb1e1a00c400280a3014e06e42228a0e8093024c05e8301161a34a469d8ca10082362c587846309d635d405881dd08b219241348db5124e00a440482890aca393c3e8806f001a00f40f681ef0e86) (q (ReplayFast.packedGroup 6 0x2c54180804106c21d0c1fb807314ba29845728ae714f2086c32d86b100a6258c33780651412195405687a4801329745308a59008e3a340198b151d4238ec32d8d3b08c6362c0058ae71b6a0d1c5728ae1002234a40fd8b0d162601047658f1f07b6014c0188e4f0042005c22b85530a1a194c65a88e5147602b451c80090d5e35d436082b9000e224453582950ace0d6c7868679010100c658a8a790cb620ec017803100cb29e434685f90ff61632018c1a3015a00c2029ca6104fe2b9c10d8041106220ac05689a70742198c106804f034619542cf87290ad9011e5898a79002201945728ae1162629e42d38011161a25d441a80471586086c32d8a5914c229740bf81af115a014c41d406580ca1b943a4406595ca2b8453c85a7045e2c344ba8835008e17ec10d883512ea2b0c13f8a7914e626dc3588399095a170c37181af0baa077c482811b091a1fec3a687b10ede04c2029c6b106b21fec0bd4051962220d44ba85f90b4e1b2c21085d50682046c2b6404f80821d0c3eb8500805325d441a8050802302ec589869f005226dc0328ae700822a2c25c8b1503ce00443c840298cb600a45518b1516262a2c34f804104fe0c3c029804f097201ec2ce828107ee0e444e580730ca21d0c035829103fe24a447b407b8cb62c4c5708ae500520c3c13f8053009e3c347658e4f08ae38ec5738db51a76118c6c5800b068e154c0198ea10d3e144c74688e510c62c541808a8b097201041ed8017196a02b40e0808b0ca628ec35782b91122156c00486c113f23aa4430854706b609b400a87c91e6619e478f83f706c201cc3a1837c801307046da8008809f26dc589402996261a7c4db8065162600a4027819e80cb2c44289404f95ce010458a81e700221e42014cb13033e01945898ae7008209fc029804f005101ae383806a809f02b43688a8b0d3e013c12281a300f612ea029ca8b16222b0c4ba883508a100a603286d11626137c0568065162a1b445738b1315161a7c02086b100de0914014823f162500a6014865b0da2296458a8b13015a2b9c0208053034600c4129402985ca12bc03f807b005101fe58a8301034619542ed85c70f561ec4211823d08e61e5c278407b87421b32037c0ad0da22a2c40f870706aa20ac09f800d00ce0b94257806b0052006c131406b8346195410a4067951606942bf825f044101964db8b1280a71cfc266859108fd013e2ef80b701421ac42298ad103c6230414880ad134e1d0c257830d0b79002649381630a020022024cdb5147635d43f040418a622c5201ec9751052048a01cc6e514f900d656886b10bbe0a444608ab480631ee4358817f04361404106874303de07b43d88119055602545698689076500b6056820c8053096c58640219a76070446180851969005e3588aa3100a01ec4d1841514a217843b087b0801f3a84019898e801b06440c780768013070469d8b0d1a4e126c51c8952800f115c74689fd0705000e589869f05e62a2c2c2811e8003001c000852b1629000658a8b13136e00340008b0f10262b440148007002e09fc0048181161a045453d87ed0da21c5c09a83dd1092000c4eb890c801309fc54f800100121ac400989b710262b4439b8a9710ea2ab438b82071456061410c880f0caa17442ef87a909b61fec1a4400d800e1ac40f38001161e204c5688b13001a26dc00982bb00122a7c13f8737152e2ab438b8207030a045410c817f101e003c2e8898a803f28c439d4017802e007c5894017962600041408b13161e005c53d80011336212c54e80d900e6000a00fc001000e0fdc1404017961a000458780391625004e3f882c0801f1fcc3f18548801b2c545888b0f000225e40068b0d0fda1b4446a81f5162500360068029000e060458889790002235458980010e6e2c3c409820701b6003c52f8218801f2a7c58885d700260002006cb11000223540068b0d0da22c3c3f68b11000225e40fa8b12801b2c3c00080391625001672787d1010d000658a8007161e14ac589800d003e1fb400287430166000400783f307222a7455c8224801f2c4c4db8017161d0016000800d161e2c4c00380050f1606242958237001e1a0c06183eb030608142e889b7002f1c1c1124003962626dc587869f040a1c1c25f85d10ad1000600f830116262c3c00687ed000e00143c5852b005208dc0298041116e0ee454e80030e8607b412f82cf10fe00040f580b314f626dc160884d043e283c5168a2b0b0203644cb89a107861a1c02788fa80072c3c58980050f160104003852b0306003400f8029090a027c11b88b7031208ac10285d103f2164c2a4819d002e0c0434f8a7b136e1d3c25f8355146615ac0018021059e11b40b8815306760b74279833f056e0ebc26284a504822c7a010cb0f162600143c58041000e14ac0c1800d003e00a4242809f031208ac102830108ee00c424c84a9094a03041d7833e803f00345878b130d3e1fb40038005031214ac58889790bae10f4561874305f600d442d807f024a0d42006c007000a2c3c3c581890a5600a4586805300420a8412f8549003e003442b8237116e0b3c2858f1f16260f6c78681571d9636d465084eb1aea02c4694826700ce116451d851108c6362c3248927019601041dc8e4f0fa201bc431856300662e145698ea1005a00f40038029161a2c3c002878b0a56) (ReplayFast.packedGroup 6 0x2a7c2a08b12800b2c540178b0d015a2a646c58db50052196c69d8cb5011607040aa8a3b06fe00cc7508d291472001c1db8045043601e45898463002a3b2c54f86b107b626dc00f8e4f0aca006413a850b03a63c346ba89ff00ea0c0c00287d100b6218c15c889101e6003c0848e8d004e14fc207827f155a25e437286e3040e294c10684af03be090c0c3831f12d2079404a83d503460d9c42680aa8033196c58a802f161a02b454c8d8b196a07042318db50032249c6ba86488033005458989b7153e103c7278db5162a00a4180865b1a7632d404581c102aa28ec3e88ea100660dfc2b2800516262a7c55c89b70d6200bc58680ad1532362c6948a390436118c3728505041a00dc3a18d75060627fc6a78019003a1aec436870f05ba19545698ab709c1007e4db8035060202b404f804504360edc1e8801f04ba09dc14b8a7907be152410987430476080c24582e9058500d60f780a8805b1ac45688035005900de00a8f1f00523b2c02d82b911220a540a3402f802a067c589402d936e2a7c19386ed0b3215aa015c6e5149e081a014c01516222c4c29f80290b56081a014c9b709bd009e4db8a9f14f229b200fc0ad135a2a9a00ac0070052005400f8b0d02fe2c4458a802707fe1004016402785362c34242817f008a076458a809f04360edc29584770bde0bfc04184a70eae018c17380c1163e0b0c1e08777025a00ac132401f9626048400a8007161a05fc10d8061090a01140148b11076e2c542958301003e0ffc200832906e6152c26a8027067a0994183401f80522c4458a8015161a05fc180865b0a56001c242804503b21dd410d8061013e02b435189a70a9208ec0f681ef02961aac0a7807d086a03040b7835e802b00a45888015162a001c00f83ff080211cc016401f962626dc00f852b05fe0034037803b04be060a016c03b00ed005632d8aa3061e1b445898a8b162a00a458886050a561ac400f8015136e00b4056802f0ef21954129821b02fe013c10685d104961bcc278402d962a0fdc5898a8b000e18142958aa5136e026c56380730a9603d425f85a310d21802014c899000e2c3424280450eea1e7c58989b70a25001e00380ce803729e4018805080132c444ba8b1311da0f4a003c00908be001a004c00916262c54014852b0036079c46c80ad0a0900a654f85408037001c5898b150a5600b45898009161a00564db87be800f2c4c58a800911b21b445868161153e150400380710a220c042958036800f002400384931625001e00480ad000e1d0c58a852b0a0a0312003c00702c22c4a003cb13162a14ac00d84571c9e38ec32d8d3b08c6362c0058db5068e154c05680291e3e00cc75080091d9629e446c83db136e1d6c3728505161a34a4012821b009235d432780050d82083437382b911220a542b18047196a28e4786897b06b6098400a87c91e6619e40038ac3106a123c3018056808f2a8c2b789a314a204a453240298052058458940299626006c22b8e4f1c76196c69d84631b16002c6da83470aa6011c0198ea100123b2c53c8b1507b626dc3ad83010a5609d45868d291aea0d84786802f009200944da8939068a00143608cb510c61b9c51c82b913fe2244181855b02da0cbc75488610a8e0d6c13080150f923ccc1c08273106a00e401440478e862c5418082a880370e4c5898a7907a202b40048b1506022a7c35889b711b2150419586e50a562c34280822300361b343a181ed03de0ca4131823b055609dc43c8202807f27a40594011954a0ed4358875d0ffe2b4c323843b0232182c42087bb0f6a068c1c383cb145620da004c04100222c340048ae7162a086c2af4037962a079c01b80b50ac100260208b1300222c345738b15001200b653c821b136e0f7c016402994f22b0c014403992fe02cc31b88c6805b196c54f89b70d62114c56880ad0a9200e4106874301ad00265898009005a00445898a79161a00fc372817f0e9100fe58a830100122b945708b1314f2010432d8a9f136e1aa451887470e8a00fc285870b10760fcc55d8073080e20ac1c884330e861d24103870d0e1e1ad42f1805c807f2c4c4db80091462130c746865b0d5238ec69d84631b16002c5738db5068e004469481fb0d2a230c286865314761484352869d1d4229e40208d750c92249c25b84c1014e028c4db8a9f101e3c7c51884c31d1a00cc53c8ecb06aa015458a830103721c2c1f98423060e119c01f402d805a2c42018cb11005b26dc08b4009962609fc53c800916222b0c4ba8835024610bc0ef40218cb600b433b4009962629e40088b0d00121b940bf87488013011c7468ae70cb62c4c13f8ae515c229e40088b0d043600240108f0d1aea29cc4db802f009a2c4c4158831008200846ba8f0d0012011c7468ae515c22b9c53c8011161a086c32d8a730dc6081c25780ad00610136371883b1412283405686b100820834105874300621ebc31c8655129617e2018c3db1d9600cc7508e3b1a76118c6c5800b1b6a0d1c12880e5147614844728863162a34a4106820b004a12dc15c889101e62184754813b060600c42ed85e109961afa018c6b10f621e9c32a8a0909d21a1c4b8804c8043196c00480471d1a00cc7508ae700222c3410d80411c763b2c69d80ad1e3e118c6c5800b1b6a0d1c58a804904161484012806c80132c4c0088b0d0012))) (q (ReplayFast.packedGroup 5 0x2c44561800d14f2002436e86e30b56077c10380310079001e00380030436001405c80090dca083458a8213001e141400581b908d6182c0f88ad3012a005a005cb15000a02e4004850503de07b41d385390a6a000c372800d001e006400589c703a225844ae81e5040e15c40a880388017001400480030dca003c006800b1d1a20d401c400b816e02847278b15000a02e432d80090a0a1b44012800d1c761b0469d8003000e1b9402487d108ae1b9c6da84631b16002c1188565066a2a8c007821b041a0e9c00982b91e1a09ec0f781ed0a7214d4109822d04763a840198d751a5227e4754809d0132142c13a8ac7136a13dc00a8cb5147227fc181816d0a2e0a2c079885d0c52004409b8aed03762b9401f401994f2017a00bc3a701720f2429c801501120d94025806904bd005636f884d0b9d004e2ce899b0f72188c0eb89290e3e2272006c00501722c54004850503de07b43b3846480132c5400283111626004c00a8009001a1d0c003801a802b2c4c58a800d000a07bc0f68aa3002a14d44664015800a0e9c2d74013847a001405c80030d9a2c4c55188cc80233cc438489c90071003600280b9000614045398b128013001405c80071546000c00485010eca00444e38ac114d22c4c00180050172196c00482df001a2c442eb819312ae2b944a6895d07920eac0d88b11154629c4561829d07ce0f9438b89e30b3e221c40e8731029a1232008c65b1546000c00280b905be1d941cb84e315a61ac41e486770756167c0d883bf143a1f6c4e0400d962a001401a82e28013001458a81ed03de1d9c2324007962a000c00280b91531000e58680bb00060014586800716222262003c325033e2c4a001cb0d0da2001404b8003000e00141e480b9162a133c0f681ef0a6a115400440078b120bac4e1813912ba25841a9872a80072c340098b0d162a00540028b0d0622001c3588aa30da20f2405c80a908aa003415982b50ac222e430e8b130022191c1f989b700ce211c2578002802b2c4444c401395461b441c58b12800f196c3f786b11546001436883c9017202340858105004608cc2d18b11061a0c843cd87330ffe1e4c408820f09da03743788a6908ea001a007c7430fa6290a006c3a7062214cc29c82b30019001e29985b90a7100161c98b13002a0014409802f161a006458a4005962a001c0148b13005e2c3432d86b10436004c00280ad002e007c020800e802f1b7c551884d00b21b94109823301fe040c1b38ad30f9e005a002cb13005e2c3458a8015000a204c00cc0ad000e09fc54f89b70086010454c802d135a00ac53c8a68800b00140208b13002a2a7c2a0400f802a) (q (ReplayFast.packedGroup 1 0x1c363800304362c4c53c80090c9a1e3c1e98b110dc61d6405f8021136e0f7a004c0051626000c05c85050a0229ca003c393162a00141888b13000e) (ReplayFast.packedGroup 0 0x5878001000a000c2968b148007000c3708ae711b22c4a001c005162a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800800a400008080002000000000000010008000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800800a400008080002000000000000010008000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800800a400008080002000000000000010008000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 87, 100, 157, 175, 183, 202, 205, 207, 219, 231, 235, 242] 0x408800800a400008080002000000000000010008000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
