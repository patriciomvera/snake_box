import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1922a44c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe55c3250)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb7d68236)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x112e1e26a)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13225c4a819) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xfbdf025c)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd159b244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x12c651278)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xf3)) (.fork (leaf 0x1a625c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf15db3b4)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc357f2fc)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11f637270)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x108e0a264)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdadae24a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x13666527e)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 15 2 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 18 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 38 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023f4708c1)) (.fork (leaf 0x15a27446885) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12a8a4)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xe21b42884d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x101dfc260)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd5da4346)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb21240c809)) (.fork (leaf 0x1aa2644a885) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12d8aa)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xca58d240)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x126645274)) (leaf 0x1e23a468871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb255d2b8)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10ce12422)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xdf5b724c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x13f6774ec)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15626c4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11c888)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x114e22442)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x820fc1e83b)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfe5f525e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x123896)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13d84a)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2644a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213424811) (leaf 0xf45e1258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc6d8630a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12363f272)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023f47c8f5)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x63e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10ae0e264)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13a66d280)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 6 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12b826)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc057923a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11be3026e)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x105603262)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x133e6027c)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3205c0a813)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xcdd94242)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x12964b276)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb4d622c2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x10f617268)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12789e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x15226444887) (leaf 0x1438d6)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 27 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x113189) (leaf 0x1458da))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe6dc6250)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb956b2d4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x113e2043e)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xe21a418829)) (.fork (leaf 0x13e2744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfcdf225c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd259d338)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12d653278)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1a62cc49883) (leaf 0x14b866))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12c828)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xc4581300)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12163b272)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1c62cc538a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xea19431825) (leaf 0x109e0c264)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdbdb035e)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x13866927e)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023c4708c1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xed5d3254)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xbe57523a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x119e2c26e)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x13a26c4681d) (leaf 0x15587a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e00260)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd75a7248)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13e8cc)) (leaf 0x1f23dc748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12223c0880f)) (.fork (leaf 0x13a25442815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x121812)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x128649276)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11a884)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10de14426)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xe05b9370)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x141e7c284)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 17 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023f47c8e1)) (.fork (leaf 0x19a2b44688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xea5cd252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xbbd702de)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x11662526c)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x19231c24847)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1005f925e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xd4da2342)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12fe584ae)) (leaf 0x1111f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11221404805)) (.fork (leaf 0x13a2644a885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf55e33c4)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x124e42274)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb0559232)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10be10266)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12689c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x13be704de)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 36 4 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 0 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(prev h 39 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x64048)) (.fork (leaf 0x1a626c4a893) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d93b0)) (leaf 0x1a232444849))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11e88c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x11de34270)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a29446885)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x106e06262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd9dac248)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x134e6227c)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x13a2540e815)) (.fork (leaf 0x16e25c49817) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xfa5ed25c)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x122814)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a64d498)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb6d662ca)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11161b268)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x146685286)) (leaf 0x1fe3bc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 18 3 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 34 7 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 27 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1922a444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xe5dc4386)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb85692d0)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x11361f43c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c628c31823)) (.fork (leaf 0x13225444819) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfc5f125c)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd1d9c336)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x12ce52278)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x7f07e)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xc3d802fe)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x139842)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1a2334648c5)) (.fork (leaf 0x1c629c528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xda19431825) (leaf 0x10960b264)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xdb5af35c)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x13766727e)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023e4788c1)) (.fork (leaf 0x19a2b446885) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xecdd2254)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11d80a)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13783e)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1ae34c2b853)) (.fork (leaf 0x11419b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x102dfe260)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd65a5348)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13165b4b4)) (leaf 0x1f23dc7a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2744a885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf75e725a)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xcb58f240)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13b846)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb355f2bc)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10d613424)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xdfdb836e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1428d4)) (leaf 0x2023f47687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 20 3 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x2023fc788e1)) (.fork (leaf 0x15a2744688b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd212423845) (leaf 0xe95cb252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xbb56f238)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x115623444)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xa213424845)) (.fork (leaf 0x1762744d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xff5f725e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd45a1246)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12f65727a)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3205404805)) (.fork (leaf 0x16a2744a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf4de2258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x119802)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x133836)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13b66f280)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 36 3 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x43)) (.fork (leaf 0x340580a012223044010) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xefdd8256)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc157b2f4)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x1388c0)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x19231444885)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x105e04262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x13466127c)) (leaf 0x1f23a46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x420740c815)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf95eb3d4)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xced96242)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb5d642c6)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x110619268)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x15224444885) (leaf 0x145683286)) (leaf 0x1fe3dc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 18 2 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 27 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15623c4688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe7dc8250)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba56d2d8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x114621440)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xfa1d41e835)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12f8ae)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd2d9e33a)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf3de0258)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc5d84306)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12263d272)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc708df)) (.fork (leaf 0x1c62cc558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d264)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1408d0)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x4e01c)) (.fork (leaf 0x13e2444780f) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xbf57723a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x11ae2e26e)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ce38c33863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1847012aa))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1318b2)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13365f27c)) (leaf 0x2023e47a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15e23c1780f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf85e925a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xccd92242)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x128e4a276)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb4561234)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xd219424829) (leaf 0x10e615428)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x142e7e284)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x2023f4788e1)) (.fork (leaf 0x15a2744888d) (leaf 0x14785e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbc5712e0)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11762726c)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xf21a42c849)) (.fork (leaf 0x1b62744d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1308b0)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd55a3344)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1306594b0)) (leaf 0x1141f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x6a0940a805)) (.fork (leaf 0x1aa2744c895) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf5de43c6)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc958b240)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x125643274)) (leaf 0x2023c476871)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb155b2b4)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10c611420)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xdedb624c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x13e6754e8)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 26 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x70060)) (.fork (leaf 0x1a62cc4a893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf0dda3b2)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc257d23c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x11e635270)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1da3345688d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1328b4)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12581a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13f84e)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x16e25c1b817)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfadee3da)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd0599244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13c8c8)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x11b886)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13583a)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe45c124e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x15226448889) (leaf 0x1448d8)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 21 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe5dc4250)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb8569236)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11361f26a)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x820f41081d)) (.fork (leaf 0x1b22644a889) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfbdf03de)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd1d9c244)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x7c078)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xc3d8023c)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11fe38270)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd219431825) (leaf 0x108e0a412)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x136e6627e)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023e4788e1)) (.fork (leaf 0x19a27446885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xec5d1254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xbdd742e6)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1025fd260)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd65a5246)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x13165b27a)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf6de625a)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xcad8e240)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x126e46274)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb2d5e2ba)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10d613266)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x142854)) (leaf 0x2023f47a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x19626c4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae12423807) (leaf 0xe8dca252)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbad6e238)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x11562326a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x13a26c4981b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xfedf625e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd3da0246)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13d8ca)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x10a20c02803)) (.fork (leaf 0x13a25449885) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf45e13c0)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13a844)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x2023fc7c8f7)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10ae0e41a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdd5b324a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13ae6e280)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 19 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x60040)) (.fork (leaf 0x1a22c44888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12b8a6)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc0d7a2f2)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11c63126e)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x15229444885)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x188709610))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x105603404)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd8daa352)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x133e604be)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2644b887) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf8dea3d2)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xce595242)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12964b494)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb55632c4)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x10fe18268)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x144e82286)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 27 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 42 4 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x13623c4688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe75c7250)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb9d6c2d6)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11462126a)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f82e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd2d9e244)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12d6534a4)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf35df258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc4d82302)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x121e3c272)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e4708d9)) (.fork (leaf 0x1c629c51883) (leaf 0x2bb))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x109e0c416)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdc5b124a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x140850)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x42004)) (.fork (leaf 0x15a2744680d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeddd4254)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xbed7623a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11a62d26e)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a2544681d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x131832)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x132e5e27c)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf7de83ce)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x121892)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x128649490)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb3d60234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10e615266)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xe0dba24c)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14267d284)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 4 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 37 3 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 34 3 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x2023f47c8c1)) (.fork (leaf 0x19a24446885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xeadce252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xbc571238)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x116e2626c)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe21a428849)) (.fork (leaf 0x1762744d81b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x130830)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd55a3246)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13065927a)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x9a11406805)) (.fork (leaf 0x16a2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf5de4258)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x124e42482)) (leaf 0x1e23bc68871)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xb0d5a2b2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x10c611266)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xde5b524c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x13de744e6)) (leaf 0x2023f47d87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 3 4 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 33 3 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 26 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(prev h 40 4 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x6604c)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc1d7c23c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x11de34466)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1d232454889)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xd9dac356)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x134e624c2)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x13225c0c817)) (.fork (leaf 0x16e25c43817) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfadee25c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x122894)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10c177) (leaf 0x13c848)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x11b806)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x111e1c268)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x15222442809) (leaf 0x144858)) (leaf 0x1fe37c5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 11 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x14585a))) (.fork (.fork (leaf 0xca12422805) (leaf 0xe65c5250)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xb8d6a2d2)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x113e2026a)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x15229c14827)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfc5f13e0)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd259d244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x12ce524a2)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf25dd3b8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xc458123c)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x120e3a272)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1c2364688c9)) (.fork (leaf 0x1c62ac538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xea19431845) (leaf 0x10960b414)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xdbdb024a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x137e6827e)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2023e4708c1)) (.fork (leaf 0x15a2344280d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xecdd23a2)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1378be)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b634c2d853)) (.fork (leaf 0x13a26c4a88d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1035ff260)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x124898)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x13e84c)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2744a885) (leaf 0x14e86c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf75e73cc)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xcbd90240)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13b8c6)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11a804)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x10de14266)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xe05b924c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x14167b284)) (leaf 0x1fa3d47687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 20 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 7 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 41 4 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x2023fc708c1)) (.fork (leaf 0x19a2744688b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe9dcc252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbbd70238)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x1368bc)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xda19426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xffdf825e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd4da2246)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12fe5827a)) (leaf 0x10d1f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x9211404805)) (.fork (leaf 0x16a25449885) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf55e3258)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x124641274)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x119882)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1338b6)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12681c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13be70280)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 36 4 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xc3)) (.fork (leaf 0x1a625c4a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf05d9256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x11e80c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x11d633270)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x13a25446885)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x106605262)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xd95ab354)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1346614c0)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1322540c815)) (.fork (leaf 0x1ae2644b817) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12e82c)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xcf597242)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x129e4c496)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xb65652c8)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x110e1a268)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15226444885) (leaf 0x145e84286)) (leaf 0x1fe3dc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 31 2 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 11 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x13623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x129822)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x11c808)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x114e2226a)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13a26c4988b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xfddf425e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x123816)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12de544a6)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x13225449885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf3de03be)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc6585308)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x122e3e272)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e4788e9)) (.fork (leaf 0x1c62ac51883) (leaf 0x2bf))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10a60d418)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x139e6c280)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 22 2 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 6 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 39 3 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x5b036)) (.fork (leaf 0x1a22444788d) (leaf 0x148860))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeedd63aa)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xbfd7823a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x11b62f26e)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d638c35863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x104e02262)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd85a9350)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13365f4bc)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf85e93d0)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xcd593242)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x128e4a492)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb45612c0)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x134838)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12781e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x15222443885) (leaf 0x143856)) (leaf 0x1fe3ec778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 34 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x2023f4788c1)) (.fork (leaf 0x19a2b44888d) (leaf 0x1478de))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12a824)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x117e2826c)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19a32c2684b)) (.fork (leaf 0x17626c4981b) (leaf 0x154878))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1015fb260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd5da4246)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x130e5a27a)) (leaf 0x1181f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2644a885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12d82a)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc9d8c240)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x125e44274)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb1d5c2b6)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10ce12266)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xdedb636a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x13ee764ea)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x73)) (.fork (leaf 0x1a626c4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf15db256)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc2d7e23c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x11ee36270)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1622b4548a5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x158880))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x108609264)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12589a)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfb5ef25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd0d9a244)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x12be50278)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb7567236)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1358ba)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1288a0)) (leaf 0x1121bf)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x148689288)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 43 4 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25ea741ce7f1d06262273fce7f1cea25ca73fce7f19be258a73fce7b1cfe254a742ce771d0939ee73b8e7b128139de73b8e79125939de73b8e811ce6245c48c890f1222240447688e710b223a2742ce851cf639fc7418e7519be275466c89b513a626fc4de894112a6258c4b989891342260c4c2897912f625c44b08951127e24dc49c80d9094e20b266cce831cee39e473d8e7f19be39d46c48cd91cfa261c48b899f125a26dc4a0899b12a6260c4b189729d073a0c73a89749d073a0c66f89649d0739fc74189549cff39ec73f89449cf739ec73c892e9cf739dc73d891c9cef3a0473b89029d0323ec72288fc9cfb39f44d34e859d0a39d466f8e831cfe39e473d89b91376269c6c4899f19b2261c4ba896512aa2514497891b1cfb243c431891099b3269c4bc887712f536264d3898f10f62642742ce851cfe3a0c73a8cdf1cf239dc4d189a5131e26446c4892f128a25544b28975130e26244bc897312c6254c4a0892d19b2240c48b80a7121d336647d8cd911f9362673d8e771236247448889031b1223f2742ce851cea337c7418e7f1cf239ec73b8e73131626344bc897512ca25544a18945126e24bc48d891d121e241400c88e711d939fe73c8e7f126139e64928e47124d3a1673a8e8512ed39d64b48e5112d53a1666f8e8512cd337e4ac8e4912b53a167418e8512ad3a0e7418e7f128e252449b8931124a337c4934e859d0a3a0c4a54e859d0a39d449a4e859d0a39e44914e859d0a39f44864e859d0a3a0447c4e85999e33344724e839cea39fc4994e759cf239d44904e799cfa39e44854e7d9d0239f447b4e81999a332c4714e7f9cea39ec48f4e759cf239d44844e799cfa39e447a4e7d999633244704e7b9cea39dc4834e759cf239d44794e799992331c46f4e779cea39cc4784e75998e331446e4e73998a330c46d4e6d9cda3222738ce6d190d39be6428e6d907e320a730ce6116a139ae7308b4e9cd339845a64e679cc22d2a732ce611691398e5a38e61906a2d1272fc009115e002a72ec009115a002a72dc0091156002a72cc005114e001a72bc005114a001a72ac0051146001a729c009110a002a728c00510e6001a727c00110de000a726c00110da000a725c00110d6000a724c00110d2000a723c00110ca000a722c00110be000a721c841106e2142720c83f106a213a71fc8371082213271ec835107e212a71dc735001538e6399800a9c6f1cc40054e358e5e002a719c72d001538c6395800a9c5f1ca40054e2d8e4e002a715c705001538a6381800a9c4f1c040054e258dfe002a711c6fd0015388637d800a9c3f1bdc0054e1d8dea002a70dc6f300153866378800a9c2f1bbc0054e1580161bb40044e1380161bac0044e1180161ba40044e0f80161b9c0044e0d80161b940044e0b80161b8c0044e098d72001a703c6b7000d381635a80069c071acc0034e018d62001a6ffc68d000d37f634580069bf71a240034df98d0e001a6fbc685000d37d634180069be71a040034df18cfe001a6f7c67b000d37b633c80069bd719dc0034de9800e19d40024de7800e19cc0024de5800e19c40024de3800e19bc0024de1800e19b40024ddf800e19ac0024ddd8c9a000a6edc64b0005376632480029baf159c0014dd58aca000a6e9c563000537462b080029b9f157c0014dcd8aba000a6e5c4cf00153726266800a9b8f132c0054dc58992002a6e1c4c700153706262800a9b7f130c0014dbd8982000a6ddc4bf000536e625e80029b6f12ec0014db58892001a6d9c447000d36c622280069b5f110c0034dad8882001a6d5c43f000d36a621e80069b4f10ec0034da58872001a6d1c437000d368621980029b3f10c40014d9d885e000a6cdc003085a00026ccc4130005365e20880029b2b103c0014d93881a000a6c8c40b0005363e1f680029b1b0fac0014d8b87d2000a6c4c3e70005361e18480089b0b0c1c0044d83860a00226c0c303001135fe18080089afb0bfc0044d7b85fa00226bcc2fb001135de16e80089aeb0b6c0044d7385b200226b8c2d7001135be16a80089adb0b4c0044d6b85a200226b4c2cf0011359e16580089acb0b240044d63858e00226b0c2c50011357e16180089abb0b040044d5b80120afc0054d5980120af40054d5780120aec0054d5580120ae40054d53854600126a8c2a10009353e14f80049a9b0a740024d4b853600126a4c2990009351e14b80049a8b0a540024d4384fa00126a0c27b000934fe13c80049a7b09dc0024d3b84ea001269cc273000934de13880049a6b09bc0024d3384da0012698c26b000934be13380049a5b09940024d2b84c60012694c2610009349e002825f000d3496002825d000d348e002825b000d34860028259000d347e12380009a3b09140004d1b8486000268cc1410001345e09f80009a2b04f40004d1382760002688c10b0011343e08480089a1b041c0044d0b820a0022684c1030011341e08080089a0b03fc0044d0381fa0022680c0fb001133fe07c800899fb03bc0004cfb81da000267cc071000933de037800499eb01b40024cf380d60012678c069000933be033800499db01940024ceb80c60012674c0610009339e02f800099cb01740004ce380a20002670c04f0001337e026800099bb012c0004cdb8092000266cc0310001335e017800099ab00b40004cd38056) (ReplayFast.packedGroup 6 0x1eda809c0df1059404603f80731c79403e41785790bde16ca806cf470179402e0e981cb03aa211441887c91009402610b8838a00f20b47fb8849095e365c2a850058ea21d3c72150038dae20f2800c19d105d3ffe3aa87571c853ff6245849510913fee0e681f49ff320b47c58e3f092212ca79bc4eb1e6d3fde20a841d10913fd62148ff38e96153a7f8c65b0cbe0d027f7c833105215cc3034fed907a1b5c46686de9fd705242b581ee9fd306ec7f3c1cd03e53f9612783409e7f051479f4fe39062129c2a085ca9fc320bc41885791e7214e42e84fdf83ae07347c68fdd8af220c27edcf8f068d3f663a185730a9d3f5e41e864f0d861b7a79cc82f1e7216ca7eac73b0a7215427e9c8430ed220643db4fd18d5a3f3e14888389f9b0d147bc81490a3d3f2e0cd882e9f9313c42b485269f8f1c5c38685191c86153c71885589f8b204441188451f1e0d227e1c82b10b63f06012882a9f633ec45fa4fbf9f622fca7d7cfaf18993ef67d78c4e9f773ec45fb4fb99f622fe27dbcfaf18a13ed64168fb3893212c27d8cbef1cae2fc27d7cc491cba312a7d6c82f03a6066a716c5391c593eae0e9882f03a607340eb88310af216c27adcf5b18193ea67ad8c0a9f4f3d6c6074fa59eb630427d1cc71066631ca7d0c5d70bba177c417884506ce066a7cfc84310363e6c3db4f9d86820d146ae8f8e9f371da43b581789f3320b425684b11bde369471f4f97905a3e2c71f8491095d3e5672d82cc9f2720b424e84b09f23354c71e4f8f864e0c7c7204f8d8b9e20c27c5c45508d638fa7c4c1a3105d3e1e72a834f04d13e162a785591c6238b27c1c35102f13e0610f88389eab21141e68f55064e39027bfc49b01aa20c27bec4b110593dce39087251ee620e27bdc60710653de61a4888906893dde41988270c0d3dd641c82f51ee7093c7b8c21d10713dbe41e88271edb195436b4f6b8a9e156471887491c853da641c821b1136087a7b3c7210e4a3d9610d88389ec70a241408e3c9dff3bfc3db8e210e22390a7b0c5e50c1d3d7e4228d311a6a0f42754c84310363aa275cc831105e162475c4f5d89f6048c4174f5b980e39646044f5987ee13542944f5783a607e27aac3cd1afa0f427a9c7bd10853d4618b82369e9f1b2471f4f4d90062112716c5311c853c163dd88d30f6d3cce0e681cb039e3ccc7824f3b9ae639027a3c03d07f620aa799c83d108a20243b4882f0f023ccc38b87c29e6721143b4882f0f021a4c799857d0b6213847a34f05839e072c0e6884510121da441787811e0a3cec3e288051c5a1fa2782c845105e1e0478288090ed23d3472187c5100a38b43f44f4d908a20243b4882f0f021f0c27c8f4d0b6615f441e8f33908a202434d8f329e9b21144178df51be216b471387fe9e9735ec6c083469e930d1c45083429e8f368c2cc4f459bf63d0e6d18e3e9e8337ec71f4f3f8292135c2934f3d8d7a38fa79dcf050e1a390a79ccf051e6f13e47214f3580fa20b2799ce3f0d7a3cc63e388029e5f1c3438b8e429e5b072c0ed8eb49e5714cc29e8e429e5307c444881ee9e4f20f435e86dc9e4b197c41e4f238f161e0c417837710893c8615986d70caa20ea78fc07d02f13c7617882f31e37100428f4f19885220ea78bc08301793c5636c883c9e27136c2698e429e230e6c3eb88449e1f20c43e784a10b9d3c3635386a50d3e02f402288389e170f4c4224f099cba3902783c3d110893c1641784eb0af616ca781c60710653c0630388329dff210c3de88cf0f753bf611088389df720cc0a281f49df333046684e4f9c9e2f2277bce4f178d3bd67278bc49de7393c5e14ef19c9e2f02726ce4d15313bbe7268a969ddb393454a4eeb9c9a2a4a774ce4d15213b9e7268a8e9d0b3a145174e879d0e286a772ce8714313b8e7438a169dc33a1c50a4edf9d0e284a725ce4b13f53b7672589f89db7392c4fb4ed99c9627d276bce4b13e53a0e74189e89dab3a0c4f34e7f9cfe2732769ce7f139539ee73d89989da339ec4cb4e939d2625fa767ce9312f939d673a896e9d9b39d44b64cdf99be257a765ccdf12b939de73b894e9d1b3a3449e4ec99d1a24ea73cce7912553b1e73c89289d033a044804ec59d0223fa739ce7311dd3b0e73988ec9d83330c46c4ebf90821e5275ec8410ef13aee41f83789d7320fc0b14eb78dae20f275ac60f10653ace014882a9d6306844174eaf83960682756c65b10793aae27484f31c853aa63b487b69d4f210c3c087b89d4b20cc0e181f29d47026c03e828501853a8641b882b1076083c3144e9f89de14047214e9d8d921a3a74dc8390cae198c41d8e9983fe085a74bc7690ed605fa74ac325065a390266cc07d02fd393e5de8e4f177d39365458e4d15193a0e73f89d11d063362747c09d013e20bc71e847d1caa38fa73fce7b1cfe3a3a741ce7f1d06268273dce931cf6260273fce7b1cfe2612749c97912f63a46040882d08d2021c4154e8f933a26c44d98d89132d39ee73d8e7512e139ee73d8cdf12c139ee73b8e7b12a139de7468e77127d3a3649b89391d173a2c215882c9d17016c213882a9d0b3a1c7428a1c9d0f283c7298a109d0b3a144ff8a0c9d0b392c74289fc9c9727bc72589f09d0b3a1473f8e8313d627b44eb89d91d0e260c4d08cd9139e3a264de8881137d336666c89b49d0f27644eb897910f2)) (q (ReplayFast.packedGroup 6 0x422289bce91226d44ee1fe83f1109144e63c08844a26f164c08d8178a0f7389c7215105811238f2757ceaf105d36268908d89049e095c41e86a50d261a9c40c883b11620ec41d984290e96441483d87e9105600ec04180bd01ea1b6c7008f98a26b36cc71f5133907a1b6c850c4ad096238147c5508f839607d2786c71d0e4a0d026c4d1211b121a9441e50ef821e43ba6c4d12105220eac1d98d891056108478682f505c20ba48478e9100fa12b2847c72508421364148908f01ea3fac05e83fb0a3d423e41e86930d3612b422984651c7e05fc0bc8d031c820e7c7da88309e1b108441e83af11620ecc78684ad1d22423c0a4856f0681359e0e581cf108a20bc3c08802a11f0ecc45883ab107a108478684d90d3e1a4c40c869b075e405c256910f1b4a11944188e3f02fe05e41cc815302963814422882f0db6423c3ad8341069205143aa8e950ab2396c6b3912f07f64022786c4d9103203d403e8feb017a3c341fd90a10fd21d1c39c91318ab244be28f85290e1a44b66e18e42a1431ebc28f507b89b2206445883b30e961fa43d7907b01ea01f47f580bd1e1a428283dc3b309b22064458874b0fd21084349869b202e12b48878e9110623a5c0d4907b1fe936268908291107a1a7c34988190d3622c41d9803b010602f406080f51b1244b480482191d2e08140ff8d4119e620ec71e84291cb23e626c4c3af075622c41d883b305c20ba46c484290e9612c43f4910f1d2e3e6c4188d03073e39026c4c83b210207fc6a88d832176087c7208d41021e362471e512d907a00ec14888190d3e1fa4804874b222144ae79b8528a25312647c651279c6a390a892c84522470e6441851218756210c14782ef0711447e6d48f8ca23b36ac6d78f8ca2371364210854ea23303d488bc07d017944567c18d0302fd444e6788e3ca22307fc41d510f8922126471f510d8af21662885c3e1105544260ea85fb105d441e42182f90711441641d908d085220b407a90d29dab137426b81789d0720ec15490811d87088c11388469ce735246a980e69d1b071c7f74e798a62155a6c4c1590309392e79b85b29cfb39f44d64e859d0a3a1e7438e4b13fe282a73ece7d1b123b444d74e7d9cfa3a0448a8e791d1a39dc66f8e751d2636244ca4e819d0239cc76088d711aa3b0c473885311d1392e7258e831da626fc4de8ed513ae22044ec5103953a15c454d5101a20220c48818833164e073c5925101a202211459385f51649440e5939065164944065939063164943fe5f18e5517c943f661f8e5b188143ee62a90b518a543e662e8e5f18bd43366548cab219a43de3e88830a19b32ac8218ca8a18f325464b90c7207340e442250c7a18e433442150f5829605fa879c721210d43c67208f8f05c60d0a877c15302f543b62278e3ea1d73e3c78550e9a15620c2873cf230f023c1a872c56b20e1438e5a9861b16a94386013800f001a211a86fc3f31091436e04a8099108d3fae7f590daa1bb135c28f50db8ad620ca86cc4d71e39435e2d8882ea1ab20c424f85831f19434e4168e8b084a404c03d882aa1a315ac81450cf8afe057c41750cd992a0da464b50cb997232ea864c1bb0a7220c2863cc951e46325a862cc8b06be3232861c1b31061430667b8e3ca17f160c2be90bf105d42be03e90aea17f20c40ec815f036542a68548844a17b0d146b48340a177023c13450b9946213ec51950b789ee212285ac2f305ee210c3918838a16720ec32388c50c8942c642484f707e214a2857c045017942b61ee882aa15707340e581cf108a20bc854c781213d429e4229039213d3bf610c88571df9429673c8e8ca1473c741c450a187f6147a84fc805108942765a9862716a9426e0a58182a13320c40aa80cd0369425e416901301c60234837509588de11d471f5093900e2112848c8451002230c403508f908a1e04403508d8c8e20ea845c801108942268099061811620aa832d06520c1421e26c83f90a3d42161a283411afa35a472050838cb61b5a840c83b0476216c120507f8bba1794418907d829620ba78cc31706323c642a7507b829215ac0fa5079a08a026c05f5077907a194483ac6cb0db541ce03b817ea0e31004390851e9e3b0bbc78e8838a0df03340678e3ca0db210c3528f230f7941ae41881af19ee06ca834c11f023a3902822d02f017a21c48224d6390760cd47c78d63046d419e0a58180a0cb076c2ef8830a0c7075c0ee883320c3179c417505f812201d4063505d8c5a18bc7fe505b8d5e1aac1c54f7f81a23dfc71e5059907a1b6c6f886d699bb20ec11b8cdd0481415e11f8897047541562ee860ca0a720b4070887501c5414641583e5116a0f7a81cd0390f2220ba827c237107541360928e40a09712dc4165049851638f27eecfdd105d411e03a9045810a38f2821c7cb074a2112820c8430e3a3c8c3df503f847220ea675cceb10ae3aca81ed03906ce40ee3df8842a0733c8c1b7884299d720ac6758cf5004540de074882ca06b382471f50339a524092696cd2d1a9633ac71e50318f6e210a817c0bf10aa030a816c19f105d40ae1c58842a053135c2a75027836220c2812c83b041608da811c2b3107a1b5c32b883aa0430fdc28f501f908a204c3c085e5100940760ff8236a03721140e983671e0d406634c86911c7d405e41684b3116e12c280ac8430e36) (ReplayFast.packedGroup 6 0x43ee5739180a3072b948c1519195c6460a8d3cae1234d46a656f91a6a2d345a48d451a595b646a2765cecb234945a656e8ecb9d962afa87ccac31d973b2c557518f9d962aca726ca891c993bbe5438eeea2cf2a147774eed95063bb2774ca811dd93bae53f8eeaa18b4314774510394f63ba2765cecb2205431653e8ecb9d96298a8c6ca671d973b2c525515f949e3b2e7658a34a18f28e4765cecb14453b867658a269dcb28247724ee3940e3b8a8c5d18b1dc13b7e5018ee09d973b2c76f518b9d96281276ec9e51db93b664f18edc9db7278476d50a5a14a3b6276bc9dd1db13b2e7658ed6a14b277c765cecb138139f676589c49cf739ec73e4ed19da239f2765c9a91d96264a740ce8121493be665f8ef89d8b2354762515d91ae3b12736ce6d22b939c6738918a9cdf39bc8634e6d9cda457a738ce71231939be73790c4a2d745ac8b35193a326463a87ed0fd21f145ae8b59168a327464c8c850fda1fa43ea8b5d16b1f6d464e8c98fbca1fb43f47d7516b987a45aa8c9cc3b232543f661c90fca2e345c48b65173a2e645ba87fd0ff232d46668cc9194a2e345c47d25173a2e63e9a87fd0ff1eb546668cc8fa8a2e345c46025173a2e6300a87fd0ff180146668cc8bfea2e345c47dc5173a2e63eea87fd0ff1f6146668cc8fbea2e32f848b8517397be45ca87fcbdd21fd46665ed91989cc72cdc7315179a2f2458a8bdd17b22e945f68be9176a34346848ce51a3a34644028cdd19b1602467a8d2cad92349393672691649ddf3bbc8c24eed9dda461a775ceeb23553ba677491aca207440c53c8ee69dbf280476f4ed793b63b5a73bce771d253b2e7658ece9cef39dc73a4ecb9d963b3273bce7719bd3b2e765894d1d92244c7634ec59d8a3b044755043a08643da934d1411071499e145882f23720a1471e814f06fa40b2932ccbd197e3be2899d1331059358e19c8d629f8f14547e34eff9dfe210a8ddc4012375434e21490d2a177395485d508988524222847c1b7211d359e0e68d66a26310048985055a0aa20ca931c1492051498630388329d37196c74d4e9d9cae3a7292fc389108539ce739882ca0af415c41d4fe99fd220ca7e1cfc31d65497672c82a4a4b739140194e479c8e014a92cce5f0615495e0da8830a4ab06bc4185253879a2112928c5d31061493e3068832a49b1844419524b8c1620ca924c6091065491e2e58830a48b17344185243847a20ea920c219107148fe1c48842a47b1ffc422523b8ffa211291cc4b3105948de2d6882ea46b1ee442152338f82210a918c5d1106148be2d5882ea45b16d4417522b8b6620ba914c5af105d489e257882ca44b1b7c41e52238db620f2910c6e11079487e36e883c9d773c8c75d521d9cb21aea90dc6451075486672f8736a42f394c26852159ca2112a747c0931d1d484e72e8706a423395c347520f8c7e20e2906c3cf1089482e1ea8844a413396c37c520787be20aa75fcf231d7d48160f88832a40707dc419520183ea20ca8ffc38d108547f61c888429e0b3c1442151fb8f76210a8fcc1ef106547de0f98832a3eb12c441651f3895a20b28f8c4b5105947be1f2882aa3db0f8c41551eb81c620b28f4c0e51059479e073882ca3cb08ec41d51e39caa09a28f0c2411075477e11f883aa3bb038441651db8dae20f28ecc0271055475e010882a9c93392421a51d58c7a20e28e9c63b1071389e71a8e26a3a312cc41651cf82a2162441751cd9062370c6e285d0a397357c7205053905a0acc82951c98c1a20ca8e3c6431075471604191c3807602f28e0c65b0ec53c468218f11106146fe41d8239046e094c76151bd8e321c3c72151bb9e8e0fe482f882aa373024404d8e3ca36f395433e51b590720a3474cc24f00763a628d9c1cb03a620c43e48844a363210c42283671e160cdc1c851af90860d9c8a14e279c4e44b281ccf370a4d3c8e79190389d033a0448a5103a2062a7a8d6d103154146ae8818aa2a3532bbc57951a795de2bd28d2caef15e1468e58b8b1aa3432c5c58e519f962e2c62880d101165546768808b2ca337440459450ffa1fe2fa28ccd0ff17cd465e6098c16a32b304c60a50fda1fa310a8c9d0fd188943ee87d8c56a32343ec62c50f9a1f231828c7d0f918c543168628c8ea31b431464850c7a18e32628c5d0c7193543368668caca31343346575187a2062a928c2d103154d460e5778af6a3032bbc57c517f95de2bea8becb17163d45ee58b8b20a2f32c5c5915177a2022cba8bad101166145ce87f8beaa2e343fc5f6516f982630628b6cc13183545ae87e8c46a2d343ec62d5167a1f231928b2d1031551458e8808b32a2c343346584e879d0e28b28afd0c5192545768638c9c9d0b3a14523515b8ae615d41a051598a7e14d47215157821a044c72051559a8634d40614f2386d23c8c421515390861a943de5151a0de06c28a7c35f06a21eda8a6c1791f060d7c3db514ba282232485a90aea29302340bf514789be20aa8a2c8451be237cc4015143871e210a8a0c6a3107944c61fc8405105601ec05e513f8a42370428f50af8712210a89ec71d224315dc28f4d899b12448489e8291105a03d41d583b1076642bc03e913f017a404c3a38739008e3b547f58e8b226144fe41680f507560ec41d9807d20263b547f58e8b0a9d44f689086a5107942264168e8b084a))) (q (q (ReplayFast.packedGroup 6 0x4802978c83d25fe119c97853379efe124c99ace571c7d4cce08a81112632153a998c78720754cbe17a8fe4a65b187c8db532b9ec602f2994c05500ae211a993cc1d0da2307a992c4d9258e3b52991d1591062477e0a590c29af335e48ef53219d16153a98fc09f1c794c761878e40a62f4c5c8fa531b905a3a4404191f32633108441553178a92491a98ac70d24694c4e79e8f4ca623149c3c38f12a61f45642ac530d9efe409a985c83301ea3a92984c7390e8e390a983c721107144268848844a60b3cdc9685303972608a45c8530185124ad290bd247242e13b47fe51ab8c0246ac75f52ff88a6119c71f52f790763b0c97b8895207d3c5e968852110563d1c78b52fda5fa38fa7a0ce051e814bf679e877f1e994bee41e86550d3e476a97cc83d255e1a4c71f52f79076479482781fb1d854bd671e91b9029e40b2979c6930d36443a978c69325514bbe0a8814b248d4bb60a8814b1f193b0e04c80951d8646e296cd2d91ea54bae232882aa5d320b471f910f08a6412a973c84525cb073441852e3907a1a7c84152e186520c8472052df8186218406352dd81360a0406152db907a210c349923525b337e490f52d7a21e20c471f814b0926409a96ac49d092638fa969c037108d4b4629388b30a414b3e415882d08a647c46d891eea593122496452cd9dd62ad26d7d2371b5e48aa965cb5304022d52964c48f1091368e6d48da2a58f020c41552c59c0a38fa85bc4f1216d4b0e6fd90d69b47368c86b52c1a16a431c78652bf89e213dc7fe52bd905a41bc8f452bb8bba41fc41881db1d61407e7c78e95203d4ae60fe8f9499ab3abc8168cd519fa211a95bc25520054ad60fd91e2a567408c958c6a510793bf677e8838a55f20f479e921ea55b20b4210845923e54aae41e865323b54aa641e8f3d243d4a9e416841723e2123c24b8e3e9a673dc46999008a54b381c85952a3908a418c92952a1a0c6211275bc83d218e3ada94fc839049e402294ec82f0742052c833818306b60d748348f891d6233a46a18e3ca53715d494cc1ed1e014a5e05a8178a52b31cc74a8c70a52728cc0908a309d830d647604d2f9072490480482111a5d3cf63628f3ca09b3d7482652919ca63ffa947c0b503054a366b78e40a26f47cc89b854ea33b155c73c919ca517210c3b7871720614a26421870d246a38a4293528788323cac2aa5285a05a35dc7c4501da03a20ea7a0cdab1e814a0e3c090d6a50342543c490d6a4ff1cec29c8552a4fb342479d52798e1649e293dc70d0a4e38a48fd52798e2a390a93bcf85106143b623090eca4eb449475a527385be0b9c7205271a37a3c6a7f9c4251fe549be72185810a6248c2936d0311c423d4a935c74b0fd143de1068f949d83080c8f14ec7840e3e528cec5391c8545de5bb8b7322ee4672764cd951091337e3be87c2a33b2e245c28b9f17363e9c7d28bd517a646748cc8c3522d544962eb85e522493b361ca839f1ceb2114767c5dd106134be6978e3c9d2735c47204ee7807e20aa8d6c36d228547fe14291fea3170a3c3538842a18f3fc4770c25710713bc67788bcea2bf2dfc5cc518d96fe2e528d2cb5916d1398e5ac8b6e9f7b3ef4731519ba336398a8d3cac1234d43e687c91a4a31f2b048d250c5a18a2ac2881d103156145a65268a64a32f29345354ecb944a28da76fca25147942968528ede9daf3b5c76f4e659cca3b2c8cb8fbd9f7a45a487cd0f9231e4316862918d22be3b848635133a0b244ca770cee1214a462a73bc6a51079429673e90a4a11f423c4194e819d0239da768ce811da139ee7408e7a9f7f3a047df4e659d023992765ce811d95465e74091969f7b3a047de51699d0245a287cce8121f1463e740918ea18b3a04862518d9d0246328afce8122bd431e74090c69dc33a04770518b9d02462a852ce81214939f67408e7ca357180c3cf51878da618aa8c2c7590cd145963ac8408a33f1e6c3cc510183be0dea73fc7d90f2d39ee73d8e7e9f7f39ec4e34ed19da23efa73bce7713853efe73b89c89cfb39dc73e5161a2c232d2736cc791cd945ae8b58c6ea2e345c47df4fa99f523efa8ced1711855393e5d28e4e9eb72e947ad517797463d6a8bacb79171945e65bc8b8e9cc339845b1517fa2fe45e28b7d17f22dd3ede7db916ea2c72aec5684ed995762b4a726ca751c993a167428a5c9dbb3a1452d4ed39da63b7273fce7f1db139de73b89aa9f7732dc65d4ec591d23b128aec8e922b9464e8c98c6ca1fb43f46355173a2e63eea7dfd173185946668b98c26a1ff43fc8cc4fb1a1fe308a7ddd0ff185146668cc8c249f7346646104e779cee265273dce771cf545866539160a31332948c450cd99464332736cc811cd939c663f8e709cdf31f4737516b986e45aa8b8cbd922e13ea65eb91709c9f2eec7274f5b9772393a77bcbb71ded3e9e5da8ef69deb2ecc77a4fa597623bd2779cbaf1de546565d68ef29de32eac7784e659cca2daa765cecb16b539967658b569cc32d0c7304e6b968239aa734cb3f1cd1399e59e8e66a32f465c7324e6396723992765cecb1cc5465e7658b3aa2f32c548bc516f962645e28bdcb1122f545b6587917aa2fb2c348be4faf961645f28d0cb092341468e58391a09f7b3ef48d1519b9606468a765cecb23353ef67658b04a2ff2bb48bf4fb795d645fa8c0cae92301) (ReplayFast.packedGroup 6 0x3cbc41c8e53049e42a41a451dfa8461d2ca03807d23bd403602c901ca3bf20ec18d876b27c205240e187390e8e0d44818926d05660eac3908f131072093c9958f850ab220c48ac81cb23bd44fe12b91daa6d309349b45423a84644fc80687e110864f840e187470e72051499281491d4620bc79b852726ea42d4a0f5421851a48fa751c84327c2070c18d874b0e8e1ce40a2932500fa05240a181471d464c24a1093009d47210c75181c3264a01f49b89301216a48fc146828b10724dd42758dc509de370c2ac8e8b26a60aa49ac91b919af053c7c45353a6d603ac8379246a603147c7a3935d017a031c41582930516026404a930126a540363f093e10386051489f932528460c6c03e814902861ce43a3874b201a20bc79b852726ea14a485a870d1e5e20e47a38e5325be093c05e83491fa234dc14690a903fa3dcc66b8d1d26523d4c1598781077a4cac4228f8522454ca6417807d1d2e1e84679858b26b248a48278097265140369f0814502921d2c3a3873903864c9418d807d0286051c8068e131e5e147c7a3935d017a031c4158fd1051646e404c809526033a0c12a91da9c27070c992807d1c264dc415983bd260220e4390908726ea147c41584eb09de370c898805907024dac9778eb0a01b1d2c3a39325063601f48068e13266a0acc1de930110721c8428f90311fa244c2980c2b325be093c980932b25ed4dc67099109039620c4937853126e205fa99ac07d0ed21d9c74b93412669403639c93091e5e4a2428f8fd120194cd60a588311c2614c47c292ef1d1612a49b59367266a4d6289fd13f06a2210a84cc4dd09ae060a752c09120593c5e09a8830a27f44fc78b52f785664bdc8dc805927d6505a78bd3e1028a052439c93091e5e3c5a89fd42327c205140a4913ea1533a547c7901f21524424752513f86a2210c1ad82b309a6394c7098e0f063601f40e1874b0fc20eac89f90b50e4220e4127834926563a547c290e9213150962eb8612a6573a2c809901d263142662698e151c26383c03e8f850ab220c48ac912f213249547a380cf265544fe3b5913f1e8e02f47e883852061508e3a5883aa843210c85a870f283f4d7c91f541d817a031c69b941b99e638f2a0ccdc30ab13c5e1a8884306be453c81d8fd11c523c5a875d0eb1089505e1d08f8510614ae608982ed257150568f790ad1b5a37b479e5413811605e2a08c83b1c7a4d6411291e4a81f100441c83f71056022ca06c40307ee502e415940983fe475a6d3ce9f0a4d40fe81f889523c947b68f68da72159501e352883ca80b42f49b68344a8070d1444d8346a18f431c1a054018d521a8491f82ef10714ffe6d88db51f194ff608c92b8a7f721146d79312a7f3394c7c753f7a39e15e40c153f59d1603aa9f9c83127e338b491853efa07623247a953ed9ade3ac29a9c5270a3e3cdc7a39353105d4f860e181f922124f842b58612a6f71d1c39c93e726f54e5638f935f27294fae26c882aa7d30acc41d53e7a2121ce483d53e5849e3c32884d06322114f8e79b858724554f860e191f8a3a70fe48e953df840220e29eec2ab056246e29edcf2110714f6685a8f0d218f20f486391daa7af043c0a6817ca7ab154445f8552a7a7155c2a984dd1d16475a9e8c83d0ca21b2c91053cf8a8638b429b852d0a4a13f442453cd851a441a9e5c42109c6153a9e4cdf91f554e0e1759382a63b0d0c1a282df26394f1e41e9223118e487a9e2c1532787043c0c15375a6ea149a9e0c84506ce053487553bf850a03029dec7470e723aac7fb84ed09fa4c229ddd1f31b4a47d29dcc82d0842405c8f98e0525fd4ede7289018a76b47cc8fa8da51c0a40629d9d11b10594ec6416842108ca47ca97ac82f056e0ad497a53a78e2e4e9a7f2c2ef1fc941ee8d981cb20f54ebe26b9376a75b42d439090aea7572f347928bcaa36b20e417791b4a5234a4474a53a98eea4dda9d3c7810eca1f0a9c6d38d10794e965b3889916c94e8e5a9820f16a94e868879226a73f3d1c1fc92c701794e76419939b83a647da9ccc1cb23ed4e5e4df849b13794b368d18a6923524b345625395a16a1c748575393844a4962805cc1d183e473615b82b51c794dce0bc923f09ba4dca83dd07b239a402c7148e42a723263c04e8990a71f2e4c44f8b90a71b1b3c911538b9e7a488a9c4c11102f14e1e5a9862116a93d9692088951ec94e1641e8f3d203248829c1c2e51c814d6e022935a9c4b3894845526fa4de20c2712ce251e994e061b6902ca6ff1c243898e42a6fb20cc0a491f8a6f73cdc4175379a38a20e29bbd0391e6e4dd645d8528a6e742d428f4e8f88f23a3a9b8c15124614d96990854f1fea40dc9b29088a6df18548e34f099e1245626b4cd6926db3604720536ba02622040755369a5c20d229b3d03710ce47a29b2cd4b21814d8e71e936182aa05fa9afc28d10714d761fc8f4710724d6e14680bca6b30aa41578e3ca6af1f343e292e6a6ab0734422507ba39a41ea969c04325a5451e7a3803b228e147a9a9d1b9018d4d465c9822b17214d3e3f8921ea69b46e4061534b8bda1e0491552179b86371c90b5349931e11e44c853478b8616629a2c82d25e6405a99bc49d266d4d0e8048d6d1c814d060a79072a66b127c2509334a67f1e0481d533d9d3e397c826533b9fa21a6c0618e3f1cb246e299cc833028a)) (q (ReplayFast.packedGroup 6 0x2d92a48c82f0af248b26cecd9d1b42153aa47c8430e423f4aa46c51f0aae1c643878e392259522e9008883240952260a481450a3d521e0e581f8a90b0164868874b1075520e41885791e1d520624c8830a51b0c4c186928ca54b4a948fa547f837220c2a3ec317107551ee74884dd0b2605e2a3cc82f0bae20c2a3bce9108b605faa3ad389105551ce4178d5b029a3ac47ae90690a4151c6418946f8bae1774a36c82f06ce2112a35c31505ce0d02a34c5930305519e1878344a8cb20bc0a6818319fe3ac2a31c31906813cee6838f3a9dcb3ed441692ff23e5514ea29883c9c9b20f4416842928a747d49dd94529ccb42d41c19030a70f00ec83c51778106032284bd06303a6493a8a4d149212e45da8b9d09722e543fe84b90fe9f73425c7dc5407a80e4e1c7324edd9dba3932740d3871d013b469c38ed09cfb4e1c73e4edfa80e3b7a852d387214939ee73d8ee49f7f4e1c7df4fa9a12e3ea28b8d09722e13b2ea038ecaa2d745248b55193a292464a87ed14921f9466684b91989f63425c7d850f9a80e4e1c87c4fbda70e501c7de50c5a70e501c8625461a80e28a2a2fd40714553a1e7438a44a8bb3ccc8fb545b9a1a3902682cd0523b1516626f913ca8af0a3c9344f6d9eda20f2a2ac76b06ae210aa29d1db20b2488c34d92c4a8a3418c42285e50bba20bc79688309afb35f4946544fa39e06a49f9544d9c5a20c2870c82b049608bc11990e0a897003c423544985de42baa23c319288b05242ab54439e7a38fc3ea8f4ca3a720e430c91d2a8834424807922d1f1a37fc887543f905a443c91c51e9838601f48f4543d907a1954912543b8a6e14b442454399d1610949f4d3e9202536b685a8761218d42b679187811e1543b641586bd0d8a43b48f790ad090e18946d68f3ca86f15dc3095435a372030291ec8450f0248f279dcd811e7550ce1a88180a863119426f8598a85f20c492288c1248d4ff684a8e3f0f123eaa9f3c3951c814d3e1ad8ec6a85b20cc07a91f89c0348948468dfb1c0238fa763c2e91d8d33568ca8ef328534e3c8c64ed3862e0514744c2f106814cd64219107050e4cd2742d2391e82487a8e7c157239e20c276ece871dba29247428a31110e28ca73dd3871cf627644eb8e891da54e3e5d3938f1751425e5fd909710722ff48c5883ca12f2fec8a08bfca29331a418c8c669d0f3a1ca03ca1f09ba28829c3c911270e20e4202890ea70f2444023890e9d0b290c7424ed39f7e3b4a965d2cb270e20e295cc35b25714df62b5937ca81f0a3481550a987ee4c02a0cc73926123c4ca0c530189b2147aa06c28b06aa46ba843c3f92159477e2ee8612a8471e048a953e18e824f829fac89d23f93a960a78ea4a82f505c6a993f4a7c34f840e181450292508c8ef83190e721d1c843874b0fba50344178f3720c220ec98090b526ea14a4854883907ee210c127882b1e5e0d2402c940ea81b20ec0e19043028a052483091b323ee503485a9407108646c48fe90a906da1f2471188311c864c8c0a58dc51d16409c066906f26b2452484b84ab0b31501e85a883b208641c4a03870d1e5e20e49918e53049e3a2c1a4940f1e6e3a7ca148f231ea60db466a807d265550a641d824f20863ac47e5814b029e20c43e488451e0e3e3c69e81fd26b2413aa07ce53107220ec2948f590806503c415811903fe50a2a06c83b0a4e147c1fb8401105620e40458059281a046441e8613285a210c8d89401269d50b6a0390310f863c8ca0f87ed2781421e0e193e123be0c643a38739284605140a4908710864184a16882f1e6e1d2c854542da85a421c8ef884327c205240e1814520c2508c78e923f23fa34d418c87470e721d2c41d90a90a1a388c79b8e9f27ce390c6e1855927fa500441e53fd9d1633549fe84a90956121c977887b1f114ff60e1807d20253356157935919aa335a854c83b1e3a42a49ba852910720fdc9fe882aa85b4f840a294230292070c8ef90610a3e100441c83f710560c643a5942b90760acc806c24f201950a692194279ee23a4e6bf8e92a10f4f840a481452846477c3a583190386418483888391076093c0e1883b0e8e1ce4830907110720acc806882b07ee44bc8438558a01b403441d52f7821e061299ac27f1c79421e3a581c300fa4caa830c4d920c23b52709cb5304122d52994c20726a704647ca51dfa3be0d4442153719afe3902854c83b1e3a4dd4294883908060fdc127882b069201640ff9243281e3dc46bf9369821e3a4a751cf371d454c4641c840307ee4a7c0ff882aa603149c29092d109ba4c028a8d15110614c064158059281d477e8ef8e2f28464f840a2876b02921d343a3874b1076501c980882f1e6e4c4485a870d0e423cbc78988391ca63d64294824f1056100c1a4805903fe3dc4921940f1ae235fc6b28e40a6234c443e153019076501c82181450ed605240a18147038646cc98090b50e1a1c847978f131072394c127834926d20d4c0fe83611aca3d4c79193231d16503c29485a91d3e3f2c8278cd5855246e2991cf85264615629b4d1b320861dac0e193691f1e21143e488310296430c8138d8119c2032c0678e41108e35bc6b98cd5034a1e0485483551ea54c063b583512061507e2d48ea3a67a3ac2854c0a1014638f28efd1df105e508c3a5883b280e0c6c3b5873906a240c41ad90b50e42) (ReplayFast.packedGroup 6 0x494c906837327cd43f687e8c74a76753ec9d954179a92505a6e0cdc1242d4f3e2a393ce9b5b36b48ed4e879d0e2962a2fce8714ad39ee73d945e9d1f263c4c893911d1e20baa8ec6c30d8e2122a8dc4e7023620aa870c25321c14bc622992f0a6771a4c99d5443a8862112a0fcf23283d41ee884907aa53b0e7c94e531da8d64c72a1cd439105950063529400a577179495d5519895a20b2a74d4e9108953f6a7e882ca997532c4214fe79fce20caa4ac4e129294c462009310a69f0c4c9a7542d839250b29cfc401273d4c6e03e931aa28f01148a3534ba69620ba9aec3f726b94f369e68842a9ff1384a7f522d811248b2a69c31529a539963b58e64a917522c41952b9863a4ae2990d4fb26414d9e9b3882caa2f1dc48db5515873a0ef2a89d0cf218554463119208aa1f0db471e550d906207341cc90c2aa171f247c654e597022e0ca728b7caa131774a78550787e613dc29155059be640eaa81c76928aa450aa74c1d929d149661ca9258aa034834447920aa9ff1d1430b94949e9f1b047a754fd88ca108c8f950e3a746438c41d54f98e4220e412b91daa2b70d048ad94f8a9f715d4a7cc149106553de4218721206153d685a871b28c553ce79194f2a1bf14941ff90dea9e7410c3f694f1908a418c7835423a846210a7a8c83b055a3d42a77c575028a3c02a76caab239e2ab2a75c0bd1a6e031aa67c82f0296533a916c28b06aa478a7a1cdff1e8648b2a74c3671e15479e8f3882ca9cf3c8c1c08f52a9cb2dec9d291a4a7572e7477b94df2755538e90788c523a9337e2de8556a757525c9d58bd322e149e639c930924f2337a88fcda5223d538677b917117a6537e7d28ef5271e2e5a74ed289233942ee3868f12a77f044408d8526a98b37046e18556a3cf479c43f9012a443425491b5283a50620baa64c8310f9248c29f8c8310f924fc2a2bc84328ae48faa4cd499108551ce6778e3ca81f503c421544990860a34a244dffa45637fc9164d7381ea514a6bbcd771ae63c2aa6ec82d202640dc158906ea9633d1c05f4d35a47e34d48fe505b8fca4f82751c401291b52349ba5025829252242948dc51e5d3a0e04c809b0122025441d93591d06016481291b8a78333c48ec4f5586ae1da48fe4fad9f5a1364417884506ce074c3a387391eaa0d541458393216a0bc417782e705be20e41fc93c11d46148a9e0c84503a605349e083951c813d567d6882f108a0d9c0e987410e9620ec3a687470e723d548dc8fcb205a3a7c0a7814d1c7a0a1482d882f06ce074ca588f8f29ba20e41fc9473216a1c84815547389b2148a7aac82f108a0d9c0e987410e721d1c3a6874b10761f947d68f5525ea13646a68f0b107a20bc422836703a651cca6482e706a6532c1c99457051a488441c8ff107f25312a39c83d105e0d9c0e98eb1205a3a7ca3982e706a6532c1c99457051a02b405480af244220e49ae8ff1298b1c84a445473905e0d9c0e994b11f1e394ca398839298a3cbca07547387f251ca7aac82f108a074c80d83971ea951ce8de85229eab20bc4228367237240b40a7814d1c7a3d54142905b85ce0d4c1c951e9905a03d48f44fad90563eb404187410e9620ec8da874d105e21140e994d329620d9c3a3873920b643ac7aa8d4d28e64efc1aa820b05160ec485d53bf905e46e47e5902d1d3e053ca5d8e3d080a4efaa39d1b5105e0d9c85a872106a247f282dc82b105e394c0a6810f237a3a8c75894bb1a1610147e14fad8e821d34417884503a61d2c41d882b29a60d9c3a387391f5a416c1a483411f1e05248da8e53080246f4a39505b905e21140e994d329620d9c12788390802416c729814d237a3a8ca5d505b905e21141b3824f1072416c12a81d329a652c47c7834702923a741a891fc9d3b20e4200872120e252ec8ea8e2b1e253eb63a0874d105e21140e9874b1076534ca5883670fca1d1c39c90b505de0b7c41c840129763a7c7518fad029e0534a64814b27823d547c78e41106234f46c18e3d1caa20f43508e9d04aa476a74ecd3d0e9620ec3a687390e823f34840854d1e264d647be8e291c5620b488784771d39537612782ef069152c64178367028a0bc4a588346a9b7082c85d54d9937e26f49cb8f7f1061535e72082df06c647f2a6acc332327464c63b515d90563b14009915ca8c3263c04989909dc73b8ca3054d385ce0d4c9a954d181ea47d2a67d1b9205935166a48d45203553367a380bca21707fc100882b116e442a9a9c20d26a5532e173835323f953260a6884506ce4f046a68f54a98f083c41554c5907246d47f2882b02924b42a07c2ef281d52b6530853b14bd3f9e0db8fe6a2e32f548b891992959530e1fb8401236a20aaa60cd511a924202a5fc45d1c7d52f67f68844a977148445f8522a9731a4c34d8e3ea96f1a7c41e54b1905e0c7ca5854b5a21e20c2a59c111282552c67c79069029a3ac29d0c82d25fe4e82965c0f527c14e8e9d192cb105552be03c8e3ca95b30d48b554ab836e20c2a54c8450f924c4aa53d1410d3e40aaa43c1b9290d529679e8844a947298452f94a18a7604e4418542f90621e243c3910f1c5a50ba744c1451d11527e79b9374a5db36ec6df92eca93b0b7c845c36b23f9449e7129127211551f632a947ca937135ca44549985e248faa4bcc7b1f4639b2a4ac7190eea4822a49cb670c62)))) (q (q (q (ReplayFast.packedGroup 6 0x55fc446816f02ee15acab99322aaff55bc41783ab06a2210c446816f06ba05dc1af957f20aa20f434f86930d3620e4a2c956b0aee4104abc902d105a46e472c8f8b25ae474282ac35110861a9441e557faafe55bc4178351108605bc0bb835b06be41547c4902d1e4640ec9f788391fa21c5c99e883d0d4a0304ab08f47007620ac26f856b0a5141567e8956b01861a9441e557faafe2114ab7882f06a2210c0b7835d02ee0d7c82a956b0326065495d8e4d107a3f4441790bf10623abc8e44e4d86a2210c352883ca0ab55fc422956f07560d44446816f06ba05dc1af884320aa1a9441e5055905e210c82a91b91fa220f485f8e4ca0ab20bc8dc8e5910863f4405590551c9b3964418902701aa033c41e882d0d263e2c8e85055a0aa4464726883caaff55bc41783ab06a2210c446816f06ba05dc1ad835f2afe4b4c67e819328e6343c7e891b91b6a20f485fc69f267620e42c191c51056137c22b85989b6b39646da883d1c9b1a4c34d8ff89b6b15acabc4d0f8d4a20f2a39d0c3204e3ceca3983d699fb20bc84b902ca5a755fcab7882f06a2210c0bb835b06be3c8c0cc903d27de20e49698fd12ac2030401d8f470e2e20ac99e84df0ad614a2abfd56f105e0eac1a88843111a05bc0ba835d02ee0d6c1af957f107233f44478f8925a63f448dc8d0f107a471405e933b10563d1c26f84570b3236d4a1c91ee9a1f20bc4478f89012a0264421903d216a4a640558d0f28060d0c18b8f25107615acabc8e4c9a1f4a6472c90b506623e3c19783c11ca63cbc41e86930d3638fc687856b217e55e4416957319c73e2c2cc4d0f9a1e338c4238ce519ce03cc7599463105a10848684ce399c2338c09b915324ba0a9c41d52d38d4a20f267ec82f212e3ac2abfc8430d3e20f29f7d3ef108555beab7883906a2210c1af883d0d3e53daa2ccfd128b14cc6421870d2661559e2b595672ae64f842ab51538ad655cc39d8556a5431c7481d556faade0eac446816f2542454cabf91090ad6184aabfd0c30bae54ca8a9c56b22a63464950956f07560d44421888d02de05dc30991090bca175c813884519c220f4abf86a5231633f496f557f86a2184c884957e99fb33f405e832f25a5454e950956f07560d44446816f06ba05dc1af856b0c2620f442191090bca175c81390ad241a454ca3992deaadf55bc41c835110864a64ab583ab111a05bc0ba835d02ee0d6c1af8d1f2062342c38e95830bae15ac3094d1f9a3e175c2b586129a3f347c2f2856b0c25347e421956b2186409c67088312532560c2bb90410e3a184c78594f120763cec68c8d1f0b3a169467d84d70a4d33eea398d4f19f60a0c958956099f733ec8378e3d105a33d4a18882b007e04c47e08eb3042a339492d8846a8e7353c69e9472ab07430c8138831108615acab986132b0604d42ac8557063222f441d824f265e3c34ac3d03b2b0b16942935583908a3e3c69d940320de3c6441652a18ad63c02ab7c35110860d7ca5b94f69fe351f47f85299a9f64a62ab5d56b2ade4a82ac0c5830b31516605e91c5008a3d1ca2c882aaaff135c99155338c26493ca7d81f8aa4746e4a9195329a17210c3c088131ea54a6e0ed9063105e17ec4224f4b905e46e48165323911a05bc1ad884306be40c47a98f230c264c8c2f285d7224a20c486190eb1ca604d479787390aad4c8e945835f1ea60d6c0b786132afa210c818871d1e0222347918e65105e3ac49918529028a04748348f4b1d9a430c2ee90eaa6470d7c818816f1ea63c8c758902d105e210c446817506ba05dc1ad926d25163c043098f47237239d499180f5253620b478c93d8a6473c8c9918e8b28723acc68590eb0fe6487aabed41f0b4a20baabdc4d7260d55e607a8f02aaef149c8fd95759c52370a9fcd0b51e5e4fe41a45573aa36135c0c155719e6607e2ab7c1e710264154ab588310bf6076c417556d83ca53eca288eb4aad7079c92753ed9e764fb2767cecf2495538ea718838aad3558c41555678ad63ad2ab2c88b02f9558e26c8ff29dc310a48f94f259e4a3b82ab0c045018134ee7c790eb1a764832aafc6a9107940fe41d8d7b1b0e40faaaec8210c25556e0a98184aab303d48fc5557907a2074841555588e611c47fb5083a10620f2aa7ce8b2a9d3f662148fd8a8f3054c0a69478aaa720f48ed947d218d55464108f009baf375c424554f81ba47ca6c2d2571b0a409aaa6cb7d274a2deaa8fd51f1061552e67b902caa93512441c4ce9906238443e693f29a5344248fb512990621f3c894551f8f9217747c64d4b9a96485ca8f8d2901795516145941c9b8715646e18f6aa9633d1ca58954519d202f2a57c08f295d551e28f94fb0aee47e2aa2cf47296202f46a19104aa3f485ca8f554386ca450aaa0d155050a450aa9fc31921a154f63c38f38aa773d047a655399c7642caa9ad535105d54de78883a11f1a39d61cb83a11ce954d623e90d69c6738cc7a655339c7a46e404f9282aa630714a9451e59aa24792a97c28901120ab495a552da66e072c92b5439884250e2a95ce2d0aa1403e80791f6aa5305148fc5527a2b25432874ce3921d154963d0850b245552d63c494b4aa47024c9414e73905a404c81b8e73056251caa90c07d010620b49e5882aaa3f031ca759472a60f00ec9839216a0bf417c7b1521780724f9e7a3851ea4a7) (ReplayFast.packedGroup 6 0x4ac67268bd299f739345ea4ceb9cf628fa9c5c83d0cae4e2aac1c2872b054fd69fa9142a8e7380ca394cf5905633d46755583840a3e1a883ce8b21a13f4641e8fd11052195c231845123b6347c35286a10d52120c41c91070e7e1fa2883c84328aa164473b91072241347e91190591c0638fa7e8c83301ea47da9c5d38b107945266808d0321854e2e40a938aa4eb49d4419510580ee44128b8ce4d16ee2dcc5c58b9f1f4e393c8b8914917a655347e8525d86ce3ac28a9d4f70d3e210a673d0652491405634f901499cb263c43e8990a9c33934a704db59052184a66ad15f19a953865ce94e0a13b20c40aa909c9c2746743e68f12a13b20c40669026a8bf3e1445e85569c97392c41753a391520f5a7b2cf6510713b767438a771db93a1e73d8e87147e4e8c417945f252629229d1ce7b1d0e42e451f50e3a1c620e49d1909d107539ee4ff8e7aa13b4274709882a9a1f5474908550b906217b4a8554739bf238fa67ec8310af2443c7c652d389e215a429454d5983a3d3c60f4fb1905e20c42bc92310a7238b47f08f371c42148a9d2cb7717122e2c5bd93a516e146668cc8fb1186a53528e4c83d0d423db2973c7cf0f8e4b9aa2cce9128b1531e31094c69d5f0c341898e40a17f1084272854e9dc33b844164e4d979a3c945e552bb9d9a04e486152d789ae55ac81c5041a21246cc7a654b587e6147aabbc7e90f9206ec4185123a3f207e42b591090c254b662b7854ea91f15aca1250bb8e721d1c79b94bb217614a2888d1f70bae54ca812c1852a4e060a744cf251d11516622d81789c63043c7205221905e1e246f28ddf244149ee79190b50f5647f26bccd79209d4ad614482af2569387e70f88b92339387e2a9854f1c3e38b2ac0c4df08ae5602a97c35d2a5d3cd674584211e6a404a874c08327113f465b68fa5170e2e6a73bd0b50f6248fa9ccd39910653f3e8a08fcea49b15cc30952cd90622bf4a5692ccaaff3b844165527aa4e20b4abf883301ea49329fec1d327fa20baa9ec82f1c2254f2a86c831108a54341cc8f3b1e153f76127901ca49b549c416957f10660d44421888d02ee4934a7d8fdd23ee54a473b84d71fa220f405e88cb2af63d1c9f0882b0a3e14a4a1c870d0e2e154c7168e2721d244ba7eed24d2a4e55fc1a8888d02de05dc1af8fdd29f6210cab9927b23ee20ccab994fb108638c47a9928b28b24fa64168f85233a3a2c45e93e89c63210c40c883c9fbb55fca988832a49b55fc44691f8aa4f55fc1a8888d02de05dc1af9527249a47e44218833289a3f4405e8f4729f63f74ab9957b105650c488d94391c624092a26c6a510793f76a988832a49b549c926883b2afe0d44446816f02ea0d740bb835f1fd655cc7ee88331086116c232882b260e53ac0638fc319e238f472c8f8b289a21149cd91f7105e1e2423e8faaa89b210c3bf8f53102220f27eecfeb1066210c2cc8fdd108a3c1438687170e4220e48fb944d105e072c4188f852872444401d882aa89b210c3c08f53102220f27eec8331fce4e6c7ee4f2d9f8e14647965527aa4e0d44a268839291e20f2a28cf1107323e326b9c833108a20bc6b99450a89b55fc41980f5276251326b9d4fb1ae551360bb8175249a20ec415803b28163a2cabf8833107a03d4a938351108622340b7835f23e647d4a2692d91032210aa26c46b107a3e2c887849d1c0a20c490f8811289a2112a93d24d107655fc4198351108605d41ae817701ea52dc9878839276220ac0ff95271fa200ec7e1940b01823a2c67891f31f16396471e8d411ed1549e1a888430d4a20f2987c69310793b9e74584211dce502a6b9c1d324014936abf888d249a47e4a7d84d71fe94936abf883301ea4932a7ec65723b5480e0e59202a89b07341cc90269e5b37242ac524d86a2210c926957f106622340b7835d02ee0d7c79685930b1a116c235845508ca20ac41e944d1fa2232c349869f1f1620e472c91c529fa46e441793311ae621143c09523207644242f68717085248047c994fb261e495a6b9c843107a11ac22a944d11964cc43498f8b106635cc38b84292a4e47d26b9c42923ea3e4c7da8d732246409aa26c83d1066210ca408845289a40c421491f52aee52d4a7d9200a89b1c5c38684292a4e47d2a40c83d10224abaa93c8332a4e53ec28592012212074c0e694811e85549e2ac8f852a4d3cb621491f2a49b4934abf8351111a0d7c796944d085247caa2cc8312273072c0e69139105d559e3529030a89b10a441991f51ae605149004d73907a11ac42194b51ae640c496d86d525e63e2c4188e091acd52d64218811119621148fd81d3039a52d44174f2da49a55fc4198351108622340a29201221210a48f985930b1a144428d8f19107a4b046b988110f4e21140e9922aa49b55fca988832aaff0d44421957f104e20f2677ccef204d5146417884528a2418c0e9924ca8a341346adc8451ab641561ca90eaa09b20bc7589069209a149aab7c319062e4344991c429107553f6060803b29fa20aaab5c54f1c6338c42ac557f86a2210c446816f02ee0d7cabf90312ad653e42b595731e323c34ab69322aad720b41af8351108655fc81887172ad649b4ab7882f111a05bc0bb856b20aa5144796944d2acd4156446817702de55cc2b583512afe4c8a888ce8b287210a4415911123ad55ae1a888432ad6)) (q (ReplayFast.packedGroup 6 0x147c2948e232831520e2b595789e571c8434f87c29a9335246a991e8ab230d6c0bc4e679dae399c765959122d22dcc795555faa5e20e29c5c71f07f2147a6a7cba71a8e353a8d5d1ab0bf9502601d94089d4b3a94417534d850a4d32a48c35d299d56ce3e487e8ab531a5495451718cae476a771c3a11c793b6e76d8ee2a6074c0c8b84da59b4a36a49284cf59f9e1a7c7b24d4f972245c2795cf2b29c1566eacd8eca9e573cac8cd51dda8364542895c77f246938860e094dca02b405442155a7826a3902ac1c83d1e7a4f1a9f4d3591ca24aa28ffc36d23fd3ec683285dd205a05744184f1b9066071c8fc4fd19e7a4f1a6adc285051641ba6abcd571ab554e6a9c855a9d1b46f47464ff38ad63fca962d2c523353cae881918ea7fb3abc7ed52c5a58a463a7d2cfa525614abe76b8eca9f0f082c7c35513aa2620c2883c4832551564eac9845f1056441c41d805908b63a4415981c701ea404aad7c56b23bd4036806883aab2720f4419856b2b2545f68be8e68aaa3554441955a1841a475a883d1072b4256bc42192af09ae569429885391e5e20f43528fd2a20f568422884632b5e210ca408845220e20f49fe86a529ca206490f5107ab42071c07a81f8a8bf38b4a2f52af906256bc421846308a256840e39481108a0734957874b01ea116c7489013220e47da957d5af2b42114423192af09ae05140e382ab056203d4a7d8831108652044228399039a20f435291f7104e5694309921f25124a2c8ed91591ba236fc7a78f2b0c9e196483590b11e0e38f41ba882ea55f20c44219481108a0e640e6883d0d4a071c9008827243e3d3c783876920d9477e40b91deab5f114423195af2a4e4abaad7d5af29f6135c78e883d1fa23c6c4228fd12b4256bc0a284d7073220c4ad2853929f614c4938883908c6114441e882f0af20d44a008fb127d2512278dc8451e220d9ca9391fd0ed220643a587e89fa32114ad095af028a135c7e881c708be20ac22d846308a23a4478d88392b06569c71081e303a644ac8094e21ab423f440e38e2106a20ef2710d5a12b5e3f44748845f105611442318f1b1072560c42284d7038e116c18c83351c424c84785920d23ba0d946a78e3d021e33d2ad3c845038e20c40e695a706a20ef278dc14509ae53ec78d87190e1e56a471695a4ab5321140e38831039a0d4441e83bd066a56a490655afab4203d4ad752af907a500440592aea90320f43529480ab5f56840e38fd11d22116c80991f90e96441aad3c831108a0e6419a8e211e160d94ad34fd1ab4203d47e855a5a9f65694a2253e98e962064a2287e90f9e16f49404e21908a0c4c1869596a25720bc2bc94fb08b63a4474593212ad61d2481c8f37225638849f44fb1905e051426b94fb0e961dd43f187df24c6511490f91db1f62106420f852d1bb236fc8584fd1877211442318fd1107a500441e884510164abaa54c845101652a27e8c3bb1fa25684ad794fb09ae3c7441e81c72b6620bca48938b07960f1c1a4955f1e4a3fb29c5d1f7102e1794a995491907a52441a89400a92356cc41783bb1fa25684ad794fb09ae3c7441e81c708b6118c2288e91292247dc7f4938b290640dc3a59320a9070d448848f250caa0d2441c83c327ea520c9fe5491ab6620bcad095af29f6135c78e883d038e116c74881e506a252443a59106a92352444188821222152461cc94dd06ca3d7c1c955b3ab5e53ec26b8f1d107a0d9cad9955faabe1a9481555b3ab4256bc0a294fb09ae3c7415882ab038e116c23184511d2256cc06d8351107a4e740e9836723fa0e4ca48882721ca54cc41c912504fe38f4739954aab6756840e3939d08b63a4481b874b220d52461b39491290247f2ad7d5a101ea56baad8d2551a1a409aa48c83d06ce406c8fe8f4f104e487aad7d5a1038e56bc8fc4fb1905e20c42bc93f31f6211fca4855af87720eec41e8fd11042472441c82ef2802431aad6ce5f24e556a67a795a9107956aead28556ab531a84a1e55a7906241bcad354e19cc62e1c8718ba129c14a0641792811c7d538672794e0ab4f45446869254ab4b22f42ac52cda59a20baad1c2ef10855686419883d104215ac780559f9a0e3424861559da32a563aa48d0d71c52524292dcfaf1cd339a492d5593906620849304eeb9dd6564a778cfaf234639a4733925b1de1566e7408ed6ab33353c6a994f0ab2f43ac1b18e40ab2b399cac851639e4643aa86cc56b21b138c608c8e309c4311fc71092289de356448b852c5a2d2440a7a1cf371e85418e1b38f549d1b3cdc2954fd19fa23a3441e52cd9c7e42549664fd1907a20747e8538ba7164894a72c1d3105e3814a72538b907a38fc9c5869524494e2e0e9882f1c7e42549e44fd19fa2118c228938b108a418c962924ea9cb380c7ef52c5907a195c231845103a620bc68f922320b24b147ef52cd8f1e435a814c56f205153b6a7692cca1c7438ca724ee393fe3b8aa03d4ed13fe438ca034e4d9c9a3bc2852c9ff21493b5e4ff8ed6a34b438c8d24fa99c9a3ea2731d0e31cc543e64ff94ed21f13ef6a7689ff1f7939868718e60a18b27fca7690c4a20753b48814edd9dba53b48b14ed9a9da3b7476c5593a9da2ad2ac8d0e316b9563e7268bd09d0f3a1c5384e7b9cf62902ac6ce8714e5562ea768ab6ab1353b455c525ba1c62d7a7e0d0e316c1) (ReplayFast.packedGroup 6 0x4224aea52bda0264af400f8d371a823d9a6e0c56b108a57c403e945506a241b41ad81c91b8220c41cc92b1039a43ac8a48153030537060e495f1108a1a9403e914f0e3a51541a8906d06b64984a12882f03a651947c790eb074e3cc26e1d5f106a25154352914f1ea60ed490f8dad29f6370c3f986129b8757c4352914f076a36b4a7d921f0e3a3cc41a89455075241b41ae835b039221146e181e51e0e473484e94251b81370eaf886a5229e0ed46d694fb24c157c6af880f5290620caaf8d5f10e4220e403e81c91b8620cca16930b259653ec9f390611de6453418b883b21a6153a779c07d25be07240bf8cf305563d8c8e2882b2872153a9f3cdc3106650b4af295f100fa53ec965930b0e2e0724a2a835107724f9c7798831273220bc3c08f5323164de488c882b1e8e1364a1c85290aaa3cdc71c8e3521553bce39088390e2e1c3479a53e78e4220e4a7d87170e1a21147f38f351061370e2b581c91b864f9c91e8612a7c720bc9f18e42a7cf370caf88721107201f40e4861320ca4f9c7bb92cb1de64184adf93210a9e20ac80990891e3240329f3d06500fa072415582b127ce20bc89285d7213a38f4a7892de9b8757c4390883900fa0d746e1861320fe17742f2882f25ba454496f4dc386ba57c439088390e2e1c3403e81c9108a184c8328f7725964b7c6e18f3510620e64a78906f01d64954745915927a93cd679a8e19233a3a2c844951b23bb502441d4dc3a5be211415583a91b8620c40e691dd22aa34f47834dc39c5a155cade9573105600eca0e53019a7638f29f3c07d27ba4b7aaf8d5f101ea20cc2b595792be157be83f90eaabe307247f595f12bca57bca16930b27ce462c9bc930122314f9e03e81c9229e4f9c0bf90610a3e149c7a380c7030e20bc27c914d062e20ec8698dc2a29b07240bf91cf22120ef478881a927c23e34990936aabdf57c4af295ef23164de488c882b1e8e136428f55efabde20bc03e95e50392453c8a6951b0a4e13e427593e719b20c5c41d90d31ed533660e483bd224a184a9f3c07d03920aac15893e6abdf57c4af295ef23164de488c882b1e8e136428f55efabde57c403e95e50392453c8a68cd92a36147c7a380c7030e3bcc0a381432596153caf09321211220ac8098f1924d23a0aaf7c07d2bca072415582b12bde462c9f355f1906615ac78054f19a7a350ca7855ef80fa4f7406155eda16e149a8b0d18922c14f9e8a7914d02fe5074a8d93e6a60320ac7a393009e6b136479a854eabd70acc18b83bcab7f56fc0bc55e984fe0e4aaf3c7212acd5796af2883301ea54c2af2c1c929de15acaf1cf010c26442477955e18a9e55e4a1c4d0ba8aa0d4468555df9e4a3fb2aeecf6d1075576e3b2919cabb315ac78050e39cc6438aaebc3c107924bd270cc54f0aa6386471655d587ee1004415900d107137067c7807d28c9562e74a8348ab13352c8de8838ab9b0fd4ae655b7a16a1c7491f4ef381ea07e2ab3d5671085339e0e58ce6a853044c1a98f1ea5634ac44195095839a4a6c84a4fa99dea3ea461a91732b3b5674a148ef2a12b211441787810ece3a5c84a95b6a56315ac9304cfb9eda20e2765c83b055203aa934cf2523b5462e8c592689dbf46547384eefa39a39447a74f31a16a1c841a4913f1071563e7c7958f1c814b86970884706563cc2ac7c2e1068541268248392a2d70a2c1aa9142a813502441550ffa8aa42d43d891fc9c9b393487f4fb99c9a3ee27d4cfa922d53bce779958e9d0f3a1c777558dab1a3bba8b3d58d22cd39ee73d8a5499d733ac52a4ed79dae3b7a852d0a51d953bde77b8cfa9deb3bd49584eef9dde56228b3d1672b113bb6776958a9dd33ba4ac55365a9f64d92a20d441106137166e28dc0aa6754cc8fb5279901249e2aa9d0832aa5507e0e5941ea4a7494c42253d3ab7a4f4a99dc6a52675574e40595c69f633ec44174f2d8a2a3cb269dcd3b1089385670a9308a53b224c94e55cbab9620ca8b8c82522e14de63529378a0a71084829504183a641029d1d3a31e154fb66aa93ecaa7b382ca9e4ce9a73620ca706ce0d19d154a6a948832a81b503442153a790124e9aae8cf250cc94fd69fa8842aa0354044224e77a8aa39da95ac07f256954c6a988832a69f04649a74ebda8aa3af2ae7cfa72329573620d8e48ab97175c75a55c1958a2944ae051998d2a1a7471f4f31864639029d2cb89274a2df289acf411c0a44d4914523da0fe3362719c8450f0238cc91e5095908a11bc84a8f3d1e613f068e7818b1c954c563be9314a2e320f435291709f4f3e9c67d4e6b9cd63f0266ac83d0d42555aa6fd4df19aa4662ae4cf252011504e6c28e409c3f515470f919d1056546ca0955c78bca184aae2d2af22d14e3e8ce88310396393e0a595c38aae4674ae155b5ab6a3f029c0c09b2701461e8c3877a9eb73d6c727938f173d4c0e41d8ba926053c5641e86cb0ca23c52829ce8b084a414c41d5349a69238fc4c7847d1321570e8ac90c29ec33d8441955c194d23baa8a8c09122a1465673190e3170e2e745cb94df232a4666958958f233156fea8d94390a9d454641881c120ca38f473a9150ab7b154c45c8556ab77108425c53799f9e1a7c9bc55b9a0fe184aadbd1cf2505507e0a5941eab6b45b47355171a2e220f2aa5cf2524454d36690934c9ce720cc2b58eb4a223))) (q (q (ReplayFast.packedGroup 6 0x504639d87491e6d4d9641981c31086418419e82ef10720bc485a807d01ea05e40bf95411a064c84939851f1e8e44c4063828b19e64d94a0853939066070c83085570a7214ec0a28367105e0d8c91e95d51e8e0fe403e80f526160a2c415817902fe0f0c1df8119021e50749b28e41272620eaa45d48b07860d1a91ec4012479357ead890eaa47b575426d84d31e6e46f4a5d55d58a3e39e48de5269a31649a29edc1c927b653ec2b59558a7b701f49ed81c92baa210c1a8923d20c23c729edd23d2baa210c1a881c9222a4f6c6af883129660ef41cf92729abf575442183510392445491e8d5f29670c349394d5fa47a57544218d5f113a20e4145918b06a2072488a817f27b6418485a94b3077a3db441d92731b060e74781882b256e42026afd23d2baa210c1a881c902f2357c88a93db216a52cc8a18d6b1c823abc0e4835102fe41841de8395073a493c422882f1ec2147c07a94b0a7b7575442183510392418491e90b529660aac15893db22860bbc41c8f210d4201f40bf851f1e8e03046a1941aaab3556441953dba31622749ed550f829e543aa16cd891071493e0c780c301ea20cca37924e9e07210c7818e3d19e6147c1fc8f4710720a340604f03aa8203d4781523d80fa48f4a7d856b28594a368ad928d068548f691e882f1e9257544218351039244540bf90611e3e48fc8c58d3523fa0a3414588392bba354c0aa8cf710625094419930b285a03d48f48f192299354e8c58e3d072e0e846a98eb902ca440475d8d552be2153c745957901d55776af595dca47b0724aea884306a205fc8fe8189247a53ec2b59200a47b0724aea884306a205fc0a58f49222a47f41b58eaf077a0d9c4228189029e473c830923f1a6a0a2c985923d1c7a547c9258d49259612a42a74f49abaa210c1a8923f23163c841468838ab7f100438f851e9e3f57544218351247e462c4218351247e0a348418838a967575442182f100fa57544218351039205e409694b30ad650b2a59d5d510860d440e48179022604b4a8d911523fa515ca59882b1e3e0fdcadf8f4927fa20ec422842521da487aadfc1c92baa210c1a88741296620ac7f780f52b7d545618895149e3f5754421835103923c7ca8d807d222a05fca1494b310564d6c07a924905e2515c8fe8d35247e0a3414588391e4257c42a7842520a620ec67b8f912bd5492641995d510860d440e48f1f2a3652cc415874105e247f491f854f20a6356c418946f24954d6eaea884306a2072403e9115285252cc415935b10724924178945723fa3c84adf95f186320ef46be926906914926aea884300fa07241a894b310561d04adf5541aa82210a9fec36327f93d2642182f12bd647f46be8f48abab5754a7d856b285943060e4908905624302aead5d50392418492451cd908a473471e8397241543062148e8b0392422481b82ab2181492695880f524920c5c41d83190a9e07241dd9088a493492407a92492be21a9403e90a92baa0724af290b50e2e1c8441c95b90f5641840bf9423106243d441795d323f247dc884914d1f823cc49ab87552155574e0e495d500fa508c41890f5105e574c8545423abaa072492490612bca1c5c38693e1233956e60e495f12baa42a403e92492b7243d44179423212a43d4ae9882eab73579438b870d2baa492403e883127c207240bc951b2339579692495f10d4a01f485495d5039205fcaf28831029620bc3c087c3029656e484ad09523ed5796af295f12baa07249248ea720c2147c1fe90711072149c78e86a500fa05fc85493e12b5e153c8fc91f71d16453415982ab056220ec90f91db0c9e10a420c86cf206e42dc67b882f1c7a0624af44ea7839257c435295d5215249249f0807d1d4e4c54818882f02f2546c0bf814b24c220c2924d0a92baa0724419923d2491386626c84250a9d3cc6959913f069142a6abc90a8a4c31d948ce50a9abe21a9403e88452baa0724854871d0e4220e493083992bd60ef441d82ab05624ac4798913f243e476c0e683331c323f9c83091151fe63e3c9a7882a9c330724aea95eb1076579439087170e1a42d442295f10d4a386484e8e3d239a3d7c7838d3f1dfa55a270cc74b1c5a384c74e8e191e26190490c5261906249849f090a90e2e1c347168721107201f40e48d0b1b8220ac70f900c9a1749849f090a9056620ec70fc8310e1a1c5c0e48e1f1a1542a6af895e50d4a01f442295d5039242a441592c5073243bc1de92b31e424ac48ed8839039a3c949a790eb1f1e3c8c1a482ef24694b16af295f1215220ac352807d108a57540e4926127c24b148308179222a41c428f854f1e3a04647c78839227e0d248118d36a58b5754af295f1106249849f086a500fa072481887651d3a546c0bc50a5a14a4b147314dc189b250e42ad55d5abaa03d495855d583923fac1dc95f10d4a0d44a2a926d229e1c5c0e495d5284620bc6e0883327324f84af388391062072403e8f34abab370442295d51fd220c2aeac3b72be20d44af294552bce3704352926d229e1c5c0e48845273620bc1dc88391c5a342c80695d5105642ecade4d0b8e96384c935539ba73620ca6e0c56b2be21a946e08d0b105e370caf2807d06a25154af38839229e1c5c8368f5306ba0d6c0e495af1062339c0a59261283e4f840c19573205a14a41fb882b00824af478c854f1a6f) (ReplayFast.packedGroup 6 0x15ac4109483290e3c02a75c5dd1a9a3a2c41e88210ad64f6c26b854f1f5a3c026a6c83d1042520c2b593db105e419403e8eff1a9a42d417782f121ba20e47a3913129d60a2c1be8e1920563db46a28830a05720f44109483105e15ac8158831290e3c02815d3db20ca20bc6a6883d1042520c2b582f1216a4374177883922620df477f807d1e8e53ac1458e19018e4f742ee959901d6070c7804d4d907a2084a41856b27b6135c4179065256201f477f8d4d205620c4765836d06ce21149ac80bd01863d1c09793dd21ba479c78081e901d63fd4837883b069e4ad49d68838a6b320f4410856b23163c0490f87f125961fa2765cf6d06a20e4a7b6c83d1042520c2b5807d23160a3414582851ab620e470c8f011eda07a4765502b9a9a20f441094830ad620bc832807d1dfe51bc6a2934d1c320a2c1aa83929a8b1774a37883d1042566478081e91a8a03aa6a6c83d1042520c2b5882f1a9a20c4a438f009a9b20f441094830ad64f6c26b882f256201f477f946f19be20ec6a680bd01860e4c815809b012255ec9ac882b267a3c048b89430a67b05cc8094d4d9042462c1469553107138667528e3c99bf49ac3a58cde99f7462c1468cfaa56320f441092b129f6184c9ed84d7256253ec3ba94551c3242d417782f10a3e20e41fc882b1a9a175c81c88311cbe49cc03d81bd2ab7043caad4d4d9c320bbc41c92b129f64f6c26b82f1216a147c1fc882b00f63d1c2938775066e0b9c41e88212ada4a6477f882f1a9a4cf405e883106fa052c7584e19a7b6386441884d7107a2084958929929f61da43ba945524be3c04a7781e9289242bc41c918b1ab64ddc39c93212a423c84075525fa7b6386441884d7107a2084958956d253253ec3b487770eea5154417925f23fe052c7aa918b051a356c1b38839108a3c04a778f6d03d24dd441d902727d235447459321290a1c3ca0c4d51905e03ac054901124d23e246a89057267935363ba946f0bba540c9518f0b05160a146a691b91c7a3e848dd933d0a414ac641e88210ad6520c3098f0120ca070c0fc5485907215ac9ed90dd07f220ac7459484a7a34f444244f438f9a1f3c7a14eff907a3bfc8c586a50d4220e41778351215d3bfe9ed90d9107a4f6cac988211dfe4ac4a7d92992ada53bcaa8861303d2135c2cc807d20b6473ca228dc906a21fa4af0818520863a8c71c882b021e046441c8f6128923cbc3e152b1907a2084958948326153bfe41e93db2b262084a2a87770ed23bfca3f94fb29de554430990af03d2512426b8e19016e20e4418840123924dd46ad8487107637546c78dbd26ce476c90f86511e824e4aa3fd3db1dfe20f4410856b2562184c70c947f22453bfe05d90609c3351bc7aa51718bba16dc754cfad0aad40561048838a9bb193c91155c5a8de3c2a8d3d1a9234e2b5c88190b92b894c2e0e19122a9630e641de5579a7b6135c2b9881f2af24f6c40f87412962210c3b4930b107a537480a88390ae63aa415987e910761f348b88e190aae14c477f918b22313aa6754807d26ca3fbc8094ea9a9ba20f49ed94b110861da43a08573103e36d475495b70ab53fbe3a085731d16153aa6ec81f0ae655e43a0857329ba153c754d3db2962210c41e842110564de438e8ea8a9bb207c9ed94b110861da43a0883100fa15cc41e901510724d94926901329ba0acc41d91711c3253aaadbc5bd0fd14c2e2b9881f1e014936745854ea7034e0441754b18ae6207cabc93db296201f492684d726164d942b980bd1e8e437489095b710720ee401d882b1fde404c9b584652b753fbe3a085731d16153aa58c83d261652c49b28741103e3fbc89192b306a20cec86052b3a7b64364959524da6ca207c41e8fef249a41940a281f8a567207c1dc92b3247d4c2e41e918b051a45dc41c53939fee12e2a58d3db09ae52c49ed87410ae6155c3b4877528aa207c41e93932616512441c54b1851a3f3c8bb8838a6174dd438f930aa7270bc4830530b9c4e47029b2c83d038e3fba927c1c32b954186a2a8769247d45de40f883d0cb6476a6a5c82b206e352c809526599664992867d0cf1061430686087e89a7b1a94421881b1d5242d486350898d821af478381d91089430678883bc9c331c748a353dba7b620f2890c71f2241358691f8d6b22853be671d9230a1e344442a74f799f1e3de418690f0a197432c77c4fbb9f763be2719d1091c653e561898f949ec33c8c3f690eaa7b74f6c7b0880b1089522e67c91d89f532e747d4558d94da56327b0cf610392522c03e817902fe35846818e192181550e1429542a1830c34a6b4e19a7b607247b0807d02fe05e4681948b1ac24c9418c8827102220cc07a83171d5e3e3c7f5883b1c32153c41590c121124c1c1b883ad241634f469891769ec30edca454f038f4e1c3438b93e2a9af535c4215559904e0514419548ba7b6522c4058844a917522c0e493db10425562a45d48b1e06512440c93daa9173c0c0e4948b1ec220cc83094fb249e20e49ed87e5288a4d94200851f0392418441987190e1e46748ac8831039a0e647f3925501ae0ef29b2c833108653ec9b2930b23fa48fc69a81cd272620c27b0c82127b5493e40c93daa9173c0c9ed881910422074421883305e20514a4591fc9e074f6c1a8881910854c061cc815302aa4c02a59ce3d02a634ea7d4d15f1f51)) (q (ReplayFast.packedGroup 6 0x20f441091daa3df466c7de939715fd414682891ee9fe720b42149452a63f33cc98f524fa49e1fa2952c82d06324c8c18b92a4a91f38fc88ece051c123d328f0c56b23c21eb43d98317107a184c78093c723b644746df86510a3e149c6c58dd52af249364168ff723e547862b591e11036184c832924d291e1774a378ea5108a3fcc1458fcf050a38f41cb950925ea487a7f9c56b1036184ca378351072620f434f8ff3273e0bc428f524d903649347918f2b107949368f0856b10363c04309924d06a20e4c88c883d20ca15ac79582f12b0a55c288cc56b0c26419478085e520fe17ac2f48eb10256439428f85271e8e0ffc6c59119296e20b478a8ff71092412c6cb8558a49b41941c0828b1f9e0a143e1924d0fe6487a926c831036e2114abc91d123e620b47bf84211056534c1cc8d5e9fe715ac40d8f0103da1f0c791861320ca523ca7795532ae3355c173882f209a053493951e1a3c2206c81851e18d3e20f2a9cc83b0e7654e29d0c6930d364e8297ed2fd1089336e36293b8a07f1d4c85b4d879076361c81f8cdb23c209241288846a5434a84421532da5fe4cb2727c17d111a060a888c20b23c702148f15417970e2e14aa68b6c9f6320bc0488fb0a11720f44168655085244ca9c1c8432706422c720542b907a1a648414d4f854e353a935c2a7077946b642182852359572e4168e910106572aa96d52d106148569ed882d26364ccc0bc511da1063a248ed53ff90624ffc88e910f242945b64189397295a45b2991c3172645399e41c8ec7105545be1568e3cab37473c0c051839f7e3b6c73d8a6d1dd228ec5288a691dd62b2c8c8918315aa2b1c88193912b3545b657e8fbf1db639ecac68a6d1dd22b3c51d8a5114d23bac565918122da39ac76c916f1cc22b148c18faf1cd22ddc8bc93a5105e2b5c9c894ed1d02399a9e1ce3d295e4f0a7b5d27f1e26517c7078f6aa78705649e154bf889a52faae3c8132b8d528678b94a0a28f0c7c18683469d7b3af4416521b908640c488bd4f91e193af688791f4aacb55940bc5187a30e3af284ec5dd101a184a70bce230a9e1564ab58e172259544e85e9080a4eb21740bf4ecf837e071476753cfa79e0fcca1d52cb86a251bc83f8831037e0612996d32d221d44be8828e3d02b205f2a34d51b1d2251a2ae5c82b084247ca66fc82b010655ca7d9cfb31059497641791b324b9493e70491f4a61b4c3441853ed8e82155a8f7c839240e47bc1008f4720113c264168de31bce1134a1f55c5a0ca5712a50d4a11e1136066c093ed1c814a663a584290aa555b6418910f1c7e1f3c9224ce599ca3a0278bc53b1e2d4e965bb93a4a4bb497441754b39062430c83594b2a90706dc99252b1a3e636448e8542190860be4a1050bda17a4dc41a252d98e824b62a77c5dd0c2548562c19214a39b4734912526587ee010441552f782b24bdaacdd59b22d13ea68718fa8ab4320ac08b95a0ab4f5284ad350cda19a4992abcc83d104255e4a7793db2562210c3b49483107a2084abc956d253253ec8a9933109ae20e49278cdf0e2e572ca93912f0e964b2c41d92752bd544be41893db09ae1da43f48557208638e489791592a26427492a8f470b32033cac98f63222d572e958884327b620f4a4184d70ed255e4a7d882119be1c5c99895cb25964672a41c83d2af253ec9588843290605147bb5483a90620e4417921b27b64ac4421876900fa20f441095792ada4a64a7d91470e2e1c34a9381c924d620ec1278317056654bcaf5942b2656505c41590d1222246e47a383f7018d49ae935874b28be410c7278830a9074f6c95888430ed220f44109152a437135c9ed4cdf90861da441095870c25493e0de924eaaf355e4418883d10424f6c958884319be15ac90d94832ae220f42b592b11eee210aabcc83d1042523c66f521b8382493e9278830a02b42cc80a921a99bf4f6c95888430ed220f4410915300fa20e42b5948319be20ec1279147062e3c328a3c8430ed23f4cab3914699bf4f6c66f882f107a20842b5948309ae4ac4421876922a620e403e95790e963fcc7fa90d1037a20ac92690d3260e38841dd93dd050234f40624cdf905e20c49ed92b110861da403e883d1042454c2b594831072337c41d824f2516564c18b8f0d1fa6451e8a3918b01794a2e26b88430ed216642c18581251654bc99d528b89ae210c3b4926d25164c248ce4cdfa7b6135c421876919be3a34739884503923d5a746c7c927b6210c3b4926a9a9b11ec91452b1907a2084958856b0c25470e14691c2a56320f4410948325623a2c9ed807d107a208426b856b1a9a4c843a5883b00b220ac9ae94ef222135362b593db09ae4ac47458d4d2af24344ab583190e961d1c41d8f371fca20e49ba82f127b6135c2b592b11d1601f46a6956b21a21d1c79b83192af21d2c41d8fe510724dd402c882b0bca2114a318347063e0c9c118935d1d1a394c7c7915706a63e52958c83d1042520c6a685e5108a175c41893db256201f477f84d70ad6578c6ad80bd01863d1c09790dd0a5242d42cd859907320d44a78923f1c4255ec9754d5b8ad601f441e88211ab63c0467d81e910760acc07555e38ad635342eb8831107a208478081b92bc535369ed807d107a208426b856b2906353474594eb26421d2c41d805910564d74a779110a9d720bca758831107a) (ReplayFast.packedGroup 6 0x20eca99824f1a7a3a2c2108e7f1056571ca1293312b0e44949a781ff108a20c438b926b1ea24fe49808e112b8534f68a988392af220b47fa883b049e3c64421854f0ab255ac8788d3d23ea1f846e894cd1b7216ec81892891ea6487c85a8f2f0fe637e49dc83491ca646ac415934f203d39fe4218421083a20ac9bc92891ea6476c90f8dd90fe637e4ae88ebf1cfe199a995c81b108555d6293957520753c3e05e8f47260e3c3c28f52dba9f607a40f681e529ce05141a8884328aa55e41dc83ab076e206c4168ff510764c6c96d8839049e4cac2a7855921e21d1c69e953323ea53342dd903125123d4c7e391591e46394c861835b2bdd4b6e8a9883ca597053441753199e8e4c1c98c90f09c634494417836b06da51bc4188399108a3b3473a94af1c624b2aa36c5e30bd651b26eec83d0ca61d8c6ee9222ab0307a40f681e529ce0514ac092db28aa55e441694fb107a36d440f93ef23e64d3495884211b7220ac89092ab22ee20e48e295d522764e54aa355d58bc237542f4882f0a4e57544225121a8aa539c0f6918b0f66448491f82ef10714fbea2a9579105a53ec41e8db50e823a442cb93b302fe20ac83f92d90aae211420a841d1ba24fbc8c594cd1cee551a9f7c81f243e4aac8bb8dbf107221248e183f12162551c41795d586ce43fa96dd4fb107a36d43a0881f10861d9438e913d0a4e4b6c6c58dd52baa3a44a668e972512487c91a907f233a36fc2d291aaabab55e4416883d103e47cc9a684211b7220acaea924cab0320f440f94e703da07a4ac088430e3a40c4ab3918b26364fbc05e5581aaf220b43a094fb2b02446c4155581aaf220b40a294e703da53ec7fa9581224253ce8da883aa2434e7c89051c5ab024712a26d4af27114b7e6778e3c9aef41a4720882f224a35da756c28d1d5951c6422920d25460e64a3854e783d2539c96f5581a31656026ebcddb1bad539e1a89324a5bf07940f681e929f6210c40d92df09ae1364269882b29ce4c24386944d28aa4c92a26c84320624de441e54e789b220ac26d84d32a36539ca2a9324a9cf210c40d87e929ce5134818937910795136421881b2af220b485a8f2f0e4238e43e288392532154c422934f238a20ec74593230c26513412781ff203a0d247a98efd1ea20a9c7c794f31a724f0aa73cf111086206cabc882d2316539c818926d29ee53e47978e13107238e43e28831269e4a642a988451e163d7c6af8e8b26464bd4696901ca5bf4b7ca8d81e92636210c38e8f9ea5bf210c0f684d910564de441e55d5a6f24aaaac0c28d22ee20e29f7cf47025e551a787c529105650e470b501383a607347394d298bda211277cc7e12461342668481849c6f38dc77c500fab261662739d5791066071cabc88331ce603d48fc4e73a7b620bca9e9579106620c4a7d81451ce61ce43a393af1e6e20e407a900f281d39ceabc8833028a53ec9ed882f2a7a39cc4189321288a14e469494552752512441c4d29a9f655e44198e73106239e42a7814527b620bca9e88430af216647489593095603d46949013206e3c3c9f7882b07b2560423695d51c7e20e4a0792df1e4654d29f7d3ef2b1154f6abc88331ce64f6c41788310af21da42cc81c31d22564c07a8d2923f253eca9e905b233a153c990871724120f6c2558d4a9ce7135c9ed541796e6505a694c5d71a51403e791900e9d1b20c42f694c89d5b3ab441c4dc59b8a20c29ffc45527fd4cee2b58f7aa2d745ac42154cd8906462c74894cca69b55e4259882ca53720c494d85fc9b0f3d1c2034f439e8620baae5c07d2b9537162748dc49af735ec6c353ff9bc64ffa996c4992659385640595b2a7f31c749fc4cfb99f620f2acbd597108957162ee95c4aa2b0a9ca8a54258ad65092708ce111c295766aec88329a4f349c9a654e7a316539a9bdc7e526f54a2e26b93daa56355e49584d3daaf247ca9eec843051a42ba710d1090bba4802a2ed57927b606e4a2e50d383724e62ad0d2d10a4e20aca8d95a09e2b15bc7fa5571a2120734894559388b6564a8e8c83903fe402479291daab27564c4165035a4721fa46d99034a317462c41e4f798ebe518a9f7c07b238545069fa914310724504aab5163907a1a7caa94eb3a1ea20baa6ec83d0d965372950c8430f024a82901d2031065570676b95c1234d41d641e865320e956860419564aa13129425155859066074c9004cef99e633ba97ace4f2aca054c1ad8f8ea23315ac88c92f50c25446683291192af256140e2957f107620b43029509108647cc98d8e8b084220ac01c811121d256847598ee703063e6c1d5883920fe34448b193eeab0b4464abc9509108615acac295c70bba20bc41881bb2a4e4ec441581112636052c0c25585a23255e441695852a9e47cc9d8842910760a9c1568f79105e175c41881bb105600e4a93811126360614ad093009ef34464abc9585276220ac01c882d23e610a441d954f108a18140a295091086549c0e28111263606148eb95a11dce0534117883925c63de2ac2c8452af2542442195851062135c3b485990b724742ac2d1192af20e640dd957f10760c5ca9383bca2335424421856b10363c02a84c56b2a123c0497ac82110795426abc860506a220f4abf883b028a20b417891f3084220ac8da95530d3e515a980c845039a4c027eecfdd107536962a08da49f9f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45be1de926b22dd3a6674c8838a0831f5492250d38af205faa1bc825286d53fe41e8f3d244557ae1a881849ce720f440a9002a0b737ec422535786a20e4a821d57913ad512eabc882c99a7334c68e944aab9b1964ae65015a16e504494350b3a1664052846c83b0cb2107c84654f18bca53c29e8c03b01814f6e3ef8d669fff3ffca015005a00a1d8a995c1cb25b557260ff91d8a02b423480a95c89c93196420f856d1c91404ea7d84d7028a4dd2945c65d0ca23ff2abcc83d2af220cc07a928b1016404c422528baaf220cc94580f5265647e4a7d91f727b64f4482191b326ae20bc82d8e73028a57aca24883b107253fc9bb4e73a5160d44421505b89ae4f6a9e8d3d120b61fa2945d3d120b655e4419881925154f46abc883327a239cc0dc90d32af220cc07a93db0ed2515482094491071410641e957910664f6c820859520b6511489393d1105e4ea42978e351c721da44218e731fce21140dc91f72212498c6c9880b214e424487f86cf2262526a820d57910664f4473981b9028a434e86991f8a62721144059312a24f55e441993d11ce606e4a7d91f92af203d441950d3aaf203d441953d1aaf220cc9e890d301ea4e72869c84521a6202c41e50d3907a55e441980f5108a4f44abc883327b61da4421877720b6434c8fc91f7106244248d991271e460db482094a90d8a4ffc86a93db24c63a2c8f5903705564042893d57910664f6c3b4884327a247dc8d9910923f253ec8698831108a1dd4a2a905b27ea43fc41c814509ae39e4a22919d0a6e14b429c91271c4a41ec36790dea7a355e40e38832a1a7434c4195131a2620fcc1ff918b27a13b0e7619080a0b755e441980f52af2416c419532baaf2071c4194d4dab9605e26ebc3a1062e49aa712c8450d963892a8ec4d90a8e20ac9188083239e55ca9d0c1b720ce217487a4d779e460d9c91a509d8ad6427299dd33b1065485690a876927b65154956882b1aee43a26e6d21f1e8a3a1290ac76927b620b43b2876711a251543ef87e7263635dc7cd90e902fe4854a8d882b239e53ec2b5901708424eec2a8883d28a637346cb8da1274220c487a882f1bf6211479e87812552547484885f9278e462c7138dd710723534ab0551da23a4bf26fdc833039a48029d0d017105a10842a88d97107a4eec24c910f0b7654ac9d092fd0f0a487cac28dfb2a3a20bc281922e9aef23440e288330ad63c02a9eceed295a29a2abbc7e92aee46cc96d5363a20a4d8aaa2d545017951760aa90729e3720f432a8feca40b53ec2b59204a8eb564c9ed882d1d221164a3a54fd8d4a53f28f7d4fb1ed539e62698e789cfb39f495791692206463c8f7527d8af2566a7e5cfcb24fa40b2945c0f527b61fa40e3928b20863c6c41d95272bd53c6e78d94fb1fea517278dd5791e35517641680f528ba03d4a9e81c71aee4b6e96d81f8a22747646a091129aef46cc3f45505aa0a40c2acfd34f107141a6834882f20ca44942f2959f1aed37460a2932ea9cf53eca739559028a3dea809c1c7202647daa73c40121b9560675691daa5b73dbc8fb50cf8b0a433a896c5592ad644b269ec28506ca0e4a7b7cf6f2af220b27b7c83d1ede34f496d9581028a539c0f281e929f63c64abc88210c263fd43f392ad10764c842a785571056107420a8dd1265649ac1de82ad1e3a41c43528765296a20e49448e9d269e4564ae1907f29653c764218f1d2802534c91f8d3523fa487c8ed92691c7a52bca37946d1bb20d2497b883120d642c40aa8d80a6570ec47ee8839080241c428f88431c6243fa66bccd71ec53dbe41e8d3d25b60514a7381ed03d253ec7b78843265655e44168f1926363c3c8c5926925124c1c3f3854ea60f3a2c2108429105620ec81993070fce1d9474b919d283a20c41d0926a9edf539ca7d8f6f1e3255e44164f6f907a34f496d814529ce07940f681e929f63dbca24883926ea55e4a1c87e70a9d50e6416931b0fbe50e4214882b107648b4ae2926b1cea5572916c20b055a48b2ae2d31b287220acaa08e3d2b8a05fc9a091cf283a05544179217106213e487f871928de4fcaae2d31b287220acaa08e3d25ee20b4214883b0b2e48e4ae2941d02aa053c90b883124f643fc38c946f1fc15716a6995c5108a205ca778613261a38c48928fb0ab8b3e3ca6b8395261a2084ae286129edf20f498d8d3d028a539c0f281ed03d253ec3d8851f0a4e362c787828d10720ffc7b7957910593dbe3d988270f623dbca99921f23b620ec6ea8dbf1bb247847fb85970ab24f6ca464d3d907a34f496d814529ce07940f681e929f639fc2a785591c2e411441580831e8e3aa48e180bd1072462c9ba83ff07e6373c41093e1291b54cc8ed91f51b7219446cb88489d531004242883923e6512441393e0a08b4c6c9ae4e178a3e385c2944e7f904234f496d814529ce07940f681e929f655e44168f191fea108441d9533105639fc8c5940126f248fc8a1902f216a350c718921724d6411273fd579105a10844158ff51076107420a91db243e36fc6ec8e7f1d5221248da937507e64ef4a4687e8a96b55e4416842110563fd441d841d082a476c90f8dbf1bb239fc7548849236a1c84a5a4ea99ba217a47544e7f884220ac20e8415216e4dd48da4d3da5b656040a294e703ca07b40f494fb10864cac41e9153107255e44168f191fea) (ReplayFast.packedGroup 6 0x3a149958e892956431c2b590b722323c3a6aac8310fce36040e2883d2afe20eca2a81cb029648b48d69413261a54b472e8d551ab235841d79159231649a4ac0944528094cae4188d81038a55fc41d9455105e072c0a5932b28da2114771918b1ac2504e418931b245a061499b8119021e504a771c831105e052c954922d27023944771930ca8db20bc8d78367015a40b2742c7e70fc636040e287df0eee1da42cb859528aa47ac742882f28da2114a1c81d3235e418c1cb9266a8db4fdca3692a9231646bc8a24e858eee165c8f593f70fbe20f474288450bda1e3c9894e858fc650943f38d81038a1dd42ca8e852b0a074c1b394fb288a3bec87f853920713a163f194250eee165c8f587e71b02071474494ab0b1e165474291271bea435c7d585bb21613a1641e8e85243e1b0c6fc92bf245150e6422883d203646bc364918b243d4c1e9de90771f593c3e3b4859528aa149c9ba90b527ba20e26c0c8330ad63c02a7ed4fd107936e66dc8dd5109154eea9d90d6a4af4b5492b50b1a88a4802a36ce210b765112944d04b0b761562a5ad57f10753c760e992daa1bf06040bf885d1b2620aa83dd58f105544dea2a858f2b36512e8e792749cfb4fdc99692809ff706dc7fd5043a08639f4a255579aaf244da945d28b289547ceabc91f29b9b55e46e65319a632512aae0d0432b813c5678a944a99b755e466d524daaf24932ab8d57128954a96abc92a4a49f55e49275035aaf240d27f9d5791fe5514eabc9452a5ab4b54a2554bfa97e512a78ccf1928954c8e991944a9e1355e478450bfa17e512a94cd29928954ffe9ff944a9d7b55e475e4fb3aaf23eca986d30d2895460e8219182aadb55b4a25543faaf250fa8b6d04322da512aa96d52d289555beab7944aa11755e484551a7a086469a957d043255d3b5e8218ed69db7410c76d4ee1aaf23b8267eccfd28955166a2c944a9dcf3b9ca25557faaf255fa712d57923e5553eaa7944aa02355e48f95555aaaa512a894d129289540deabc9452a55b55e4956510ba216512aa3bd477289550bea17944aa9b35364a254ee5aaf23b92a20d441289547aeabc943e9d0b55e474250d5aaf247ca978d2f128954ef69de944aa72f4e5ca255333a666512a98bd579262d4ed6abc93b4a77355e49dc53bbaaf24eea99bd33728954f2e9e5944aa237446ca254dc59b8a512a9a2d57926894ec6abc93b0a76755e49d952e9aaf24ba2953d579254d4b3eabc92cea5ff4bfca2554a9aaf24ab295fd2bf28954b26964944aa5e74bcca255131aaf244daa03d043280d43e682190f89f7b410c7de50c5a0864312a8cd5792a31364e88d944aa26755e4899510fa21e512a82ed05d28953dfe7bf944aa02f55e480b4fd99e32512a7f1cfe328953fe6abc8ff89ffb3ff4a255007aaf2401a7fbcff728953fd67fa944a9f6b55e47da4f7daaf23df27ccd5791f313e5eabc8f969f173e2ca254f93aaf23e4aa55c41d2895431e20a944aa47355e491c4dbf891a512a913d579244d50de214944aab1f1084a2550a388ba512a872c46b289544f622a944a9c6b1134a254fcf88ce512a86cc45928953dee232944aa8df1254a2554678916512a732c49d2895338e24b944aa65b1264a2553f78922512a825d579209547d6abc91f49d1355e48f951f1aaf247c2ad4d44b107a117422695a9297d3ab601c82f11d5a3a2293cd18b296e450a8f0d16326bd3f96abc93b09d5b3ab474d4cfba8961d0c214854ea14355e4850944aa1a7473c8695549a0325522a35d44b1e4a0d4440c946b107633ec1bf8343264a0f0c7fa856b240151ae7928351062e3b4ca3592c106823f941a2838706fe20e47c791e12a064c6c88a51e1aaf2394c40c93c70d3e0d448f08f2b1bf249e46fd920127ee20c46f094e5287e3a4488a527986a24c942b587390e8e40e493c51e1a89642d41a887e905de20e4971869f278e476c70182e7062e3c941a28f8f1e5637e49fb9325263647847c59114a7ef55e4a258dfb2b0a20c441793f710564cb480b53f7a8960d44041810f222a4c949fb8ce299f70d4467d839322864bec1778838a4f349e47d651dda8963a2c21491dca9ab535441e512387f23d1c8eb5401829e05fa99dd33b107a1a94421835128014cee99d912306a23992891d12328ce51bc7bd90d9107a487c7e78e3519aa44f4aa44e359e4a07ac71a80b502fe02eca8d90e50ad6428aa33d46f1c6a3dec86c8843224607ac05a817f107a487c7e78f25227a4396abc944b1a06546c7bd856b21ca4ab43098ff5107220ac83f883b023221147c794672b1d44f6abc8dd92a3615dc89e871d286e19843af83f1090a149c6df8dd5200d448e7bd81c5224551bea378e351cca07146a64e6590865154818871d1cca3dec1db90c6a8df38d41a8931b038a05e286cd0d910860bc499d856b10860d443099065293247f405d946f29564b6a86cd0d906a24cec0e2947522314366a2590d90a36145c90a8f19243543668189455267644640e29474a5774aec4184e35a896564c71a856b09ae549c88c90d91fb220ec9ca94c30a3d4366a258e3521b2364cab78f7b218d364e6c9918b1c6a549c86c923e9b271a9441e4e35908638d4352883c9c6b512c7bd956f10861da490d4f7ba9f63dbc7bd4dab9b6636ac94153a99086206c8185127a316515479187a32285)) (q (ReplayFast.packedGroup 6 0x136487990172ad6156441c85bb270220c498281b71d6540f62b590d128f2209c7b7907d063253c441c903d1056563c26c957510764e04968903b1c52506281ed47929e220e486888271ede15ac7bb884520fa0c6490d808326f207ac81e883b0e8655d4a018eb5269e55cc9658f8ea07b15ac8688f7728f2209c7b7907d0632486c9bc81eb0106462ca78933b2126419475a882f107221148348e99207a0b8417494651aae390299dc56b21a251e4413933b1ede424c83e831909ae3a14a78921b23161a4ca8c882b2aea20ec9e590691baa147cac3903b1b1638a475f879d233e45942ff8d9b1b0d5466ac78f7b2a31366e6cd94ab25363ed47c59288aaeb50dcaba92c11fe54f2e86888271ede41f418c856b0a4e4dd4834918b222d4346a3c8842a9e353c4421507da0fa4344a1b883b0ad63a2ca3c88431d0a4f2c4158f752ade0ab441e882722a6567ca9b556faade51e44218e851fba20e441e94f1904e454a7bad56f286e3a2ca3c88431d0a3dd440d8fdd1072454c41e4f75906206fca1b883b28f2210c2b582a7055a20f441391530c263dbc99d88391eea00ec8c5808329e2030283ed4791086206c83e4f01a8f2206c421507da8f2210c2b5907d106220f47bb909323be5094422882f038a3c74780945506b60d74a9b85530b765342a9bd33b0ad6364c415947922a620e401d91df108a210ca12882f212641947b78083286e477441d951b021e3dd42ab918b25e616dc0609069237240f4a9b90ea9e0320f42b5907d1062477c422947910863ddc8499065038a509441785d90bb63dbc7808e791b2620ac04193d702f24c9408c854f0aae14e479793bf0a3e362c7fb8f191f1e377492983450d9a552a83ec83d0ad6364c415907d257651e44218f7727423ad441752bb8ad6364c41594791086546c2ab810f023251540b88169212641942df8eb506ba4aec4178e411cba4a148dc83a12b861c5c81d8f23209941f6041856b1d6a41f47274f018ad63c0475a882e9e0315ac7808ecf0ad6364c4158083266651e430995d9107a07ac0bc909b28aa20c48a9883923ba154c2dd94d09d9f15ac75a8ecf038a3c744224ecf8ad64ccc3098ecf20ca177483f8181030620c41ad8083253a20ac86190bf294256f2974d58f25d1424e2b586129bb7211436592231bb6424a75aceb528f2210c980883d1eee3dbc30995c720ca175c89292db1c3220ec7f994370caa4c6ca6888392a7e20ac7bc90b505d254127bccf251ef2364aa9fc6551072195c7928831108a3dbca3c88431d6a4d3ca8290b525820d0ca9f93c51f1d541642190312a0a40ec34d8f2325aa357a70cd479108620f49808e1910721a7c39090309c3320f4980947922a63864415808328f2210cae388450c26175c418912520ca3dbc98092b91eea462c834903b2b0e42b4a8d84d725e941a685a8e989eeb210c8188317222d4ae670c882b007651e442195c7108a184c2eb8f6f26023ad408892b91eea462c81890b502621c748a390689eeb4ae499d952f1c3220ac0ff803b28f2210cae3861326023ad47ba8d71207642d474c4d71a24a175c832947910863c8c8568d7121cd3866a3c8843107a571c30991250bae4194980933b1d6a3864818903b23161a7c79190ad0b4a439c41c92d12a5e011495c8d7105ea3d926b8d0651ae234e4ab0959924aa56c49b65561a20a53c4ab04e19a8f2210c7b790b51c32458c41c4e19a8f2210c7b79381a16a364c38e824f28c54c0641e947910863ddcae386130bae20c48928e8528aa3ad46a6931b2a3605fc7ec83bd0fce3fd42a7883b2b1e375c156882b02324c0275ac1bf038a20c441985d70ad63ad296fc83b286e1d2c8e34f87813646e4823828b055a3e1aa78d065237220bc89294f125bd4f4614693d0a13b135c7fa5479907a2084a3c5097a9f60d12a3cd4790ad6184aa3ccf6f28f207146c04f6fa9f63dbc7805479a0ca51e2aa4d32d27ee4bccaa4547986a24c942b58ff5107620f4309931b28f2425c422909d20fe1794418817f2702375c7f2882b245a46d470c93c71c621b1435e930d1f164d32a3cc351222a3f94415810f28f257aa84bc56b06a24c947ec8ff51076184c98d9097105e4494a1283bd24d620c415694711a7a47848b7936306c641ac0aa8fe52bd620ac08c93fd2b4e4fb2a38c83d284a20c42b586130bca44941a89325216a0bbc17882e724e620e42938f8f1a76397c9e38f3728e24d8c3a394950c3a3bba84bc36723c20bbc173927310723e3c1ca9096a3c30d448fe91e126ad425e84b93a3278d53a6422839929d1449e41c83f30c5e538a742ce850ed2210aa9dce850ed2210a995d58f1056020c0888ee69aab20bcaaa90d69d0b165c74292389b7320c428f85271b1636e4a1d9230aab70e7caad8e409d0b3f9441585972afe20ec3f18d810b1e1654a2a87690eee1dd43ef81c51d0a20c46aa932b22120734422953b1e46449ca8192a9050a48b47288dd71c794cae2ca85970fc63f9441587690eee1dd47428d55265620c46c081c51d123a2c41e957f1076515498d8dbb2316449c8308d61282605ac0a9940910724f1c34891352b5a3cda6ddc7e31b0207142cb8fe510561da43bb8e8526563a24a5590c7243e476c6dd8dd92232480477d94fb216e3c3a88cc7e323b6487c6ec8dbb0b2e3f9441587690eee) (ReplayFast.packedGroup 6 0x3bf441d83411aea50dc75790a12229471e1a88ff11d423fb48e388449d43462ca5b923ea38f0d4483e8833038a4c6cac2882f21a63fc490095cb244a4b0caab91c6a587442474294e50b323e2c6fc92c2a38f3fc48e3834720fa0d4441981c52402442498d817f239e06ac75088451fb60f0ca5394cb1032554a750c7c91fda55247c655cbaa36135c83e8833038a572c7c151c786324c8c18b8eaf107639748e386171c5a4f528c3c833037637ea70ece1d230e3a827acc4751c4a428c75e51d18a5248ec86e4deba47614a27d4ca5114dd4b5ea7d814525ad40a63a19028aa9b135c2c091759d0a1662794d4fb0ad63ca28bcd17922ea55345ba4fbda42e3d1c91d8528a68f4d1c91c500ba1ca44f47a794b9243d39a67488083209741ec8254fafa3063ebc73494171ad2402c747915d1f7a501c7d4510d89ae3e2c8865337906606dc9cc5349a6924e444174f7f9d223b542a753dfa9f651a42a754c7a98e4f7aa8ec5151b01518e127915a9d7b50dc75e55d9a16a576438e907d0f52071438b870d1b0253ec8ad8feb2402518c99191092a5653449dd88312972073488e4e1b908a073470d54a5a446416439088391b0240dc98d93b92a3647726d7d109039a072c6d794a49c5f2b5c0c88ad49b1320646c0556b8e4220e4a7d956b028a44240f08f7727d636248c5828d107a4f4c0e69139108a20447a99455290636029e9c72110721c5c38688311c5a3dac41d924109b23c4c415808303fe4f4c717951ca4831c5c38694091f093626a7d8721107255ac0a28f7727d63cb26e5cf8510614fae7a3803b27d614a27b5d4371ed53dce83490b29e5b42d4a7d870d1e5a20ac834883b1fea4a643a594371ee63c4a796cd9309b21f946c04fc7a0fa20ca834c72120d155ae83e8832a4ef48ec294532fa86e47d2729c831106638b49f9910921613df68088f7d265a56a26c0cfd91fea360438e8721107248ec41d8e530a5205149974e539ca620ec7a387211072093c6c087170e1a502493b907d216a54bc2a7956b1f0a15647e38f2d0fce20c48ac8dcb1b1249048fb925529a23a247bf933705023f3c6f591d11055490688491390396392a6c4c8392a5e36241d58399074221149208f5926c605fc1408e91010641427acc59921ca44f49545241907205547b18e3d263649046a080c0a89f3c44884944ea4ef06dc93b4e53a812360491d872110721c7441d824f216a55ac1a48dd11e5e14a47298f5924ca20ac0ff934f1ee234cc9fc8e93108a420415682a71c7a404472890a3220d5026ac7882b286e20ec74587211072020ca04811903fe1c7412790b51fb20d249218d7f26d1388e7fa883aa4773ddc91d8719108620e41a89448a4773ddc421923b1c46142c28390b506a234d48fe8367105e13ac79b912d1fb250dc41d930925cb41f4419919d25ca41f4419919d0aae20c48ac90c9073241ac8b7523b9eee210c1a8907d106607147bb8843216a48ecac7882b108a388c2858507272a4f7441c8083286e20ecac7882b1086534c83e8833107a4c8c91f918b23fa52ac86395df1fda0d243288d6f1016487c36790b7260e20bc9c7919d2ab620c29b0ce3d295e4d8291dc50b0a0e14342888e16a13f211484f88cd24753dce71d90b2a6d31c8441c958f105650dc41d81ff007647749b48f729eef142c41e8f77038a3a7c40c85071fb21c8441c87171c46144485a912d1fea4674a6285571b263a2c41d88311e5e389c8ac882b049e38e485581ff1fba0ee41d8906b22de4c646994e9f907a142c7bb85071fb21c5c3908e230a1a144485a874b0e7242ec9bd93091d3e371c41c883b049e20bc89693191d16442c921904f253e351c14491b919ad43c61fb958f21e154ee2bc953b201d3c0671a90a325013fee7fd88329c370e64783553990764ebc26b94372a7135a660f8c1d056a20f499388449a1b34346b44cdf89b2337a83ed07d0fce386a929cf4f24a533d66ba8cf49c37386c7809479108641f418c856b275220e417a883d1eee3dbc75b875f0e8620ec99590369d6f37441a0883b1e4a3fca9d4c83d1e0251e4421907d06321a7c7b793a9216a3adca7a53cb8b82412a70dc83d2636386c9e5947929e220e48688827212640f483f90650ad6571c7bb933b21e6477c7b7907d063255cc0c195751aca20ec1278f0d2076149c791957d28ca413439e8ecca7974344413909320ca15ac81e95c71eee386c99d90f323be3dbc83e831909ae41fc7f29575105620ec9e5947929e2486c41c918b049e41a474c903b1aba3c8cabe8eb1209a1cf47ae8ecd9d9a501486150f38ad6477c0db8830a67715ac8688f77207a477c41881b70ad6434481e95c7105e477c418933b263643d299dd0d1104e15ac81e91df10623ddca41909320ca55d441d8e1b1ede41f418c907f1fca20ac9e5947929e2486c41c918b20d23a6481d82e90e8e55f2abace1b21a2209c7b7907d063215aca3c95749c3715ac8688f77104e40f48ef88312126515483f81b71d0a4c6c0bf503da0fa40f43a5883aa07b4344413856b1eee40f4a2a931b20fa386c99d8f6f212643cc4159117105e5094418873929063cdc9e551178ad63ddc0e294550ad63ddc9d08831104e211498d93d7212641947b7907d063244dc3ee8d4d262e04649798f8f222e35dc8ed8f0b1e4a1d7c84250f3ab1e))) (q (q (ReplayFast.packedGroup 6 0x3e1c9e888390fb64f1a68cd2db2186409c68c8f3b19c2069407b90daa0f720cc9d0907b106606dc87a8e911d11390e7218831265a4bbc1a8907d1066071472c9469029e05346b1884520aa0d9c69e90489ac74bbc1a88e4310624cb483e8833038a4d5441d9469029e39646b1882b107a557c91691ad1c79415617382df1c8221141b381d320a9390e977835120fa20cc0e28e4321ea20ac748958f1d114bbe977907d106620c40db81cb1c9e359442283992292052c8138e6520960d6c42192c7296e515439090eb1e4647ea825c1b7209643d2727d07d10664bbc41881cb036e052c6b288450732409c7328e4f1d2248e2963c83926aa41f441992ef1062072c0db92c702960ee41db8d011d16563c7ee882aa58f06dc98d90f49acb210c41e88111bc237a479e907d10664bbc41881cb036e4d5441d91f72a16488c9e3918b1e4a20e46b2835b03fa0ba487a80b1201135966b2907d10664bbc41881b7039648040a5884324ee4b1ca228e5926aa20ec41e88111bc237a479e93c7107254bc8dc92231e4a542c8c594fb2b4e030401d911b1055569e41c907d106620c40db81cb23ee052c72c8de11d2201dc05892392a5a569c1708d2ea58f4b1c84c5445a0fa51144195277907a1a94a85502189b240841fb92769acb41f441992ef106206dc0e588431aca5154900814529f639641ae814b263655cc6c28f392372542c8c594b7018220e401d882b2b1e34066f08de5075647d496a90269e73210c79c923b0a52120ca854d85a0fa20cc9778831036e072c4218d6528aa052c98d818306b60d7418c9355107639646f08de52472382496a8e052a5a409c6c28d01073239049298839049e0b8442191b9107a4a1440890912542562a929d4b72a15359683e883325de20c40db93a121ea20ac748958f1d1151a60bf81811d22217483d9226a5df4bbc4228843107a557e4088de11bd23cf49aa883b278e557ca1ac83d102237846f48f3d265a39646f28f27287e405c9e3918b0d4a3a444158839007650d2977d07d25de20cc41e8de51bc250fc74881b7029651a49969017105643d40c1908f29f635949e28f8f28aa210c1ae8819107a41f441981d310863964929918b296e20e46c495672372511a929c83d1bc237a4a859252a5df4bbc29d907d1066074c996884326aa20ec6f08de51bd207146b1882b0f9e3ecc8f585491d2220f440c87e928aa1d9474b8f9b27ae38b40a781191cba3904757839522de34ec79e921d1f1e08ac92c5253a4a6487aa85c83d10223c9a75ec83d1046420a6b1d32d202d412e748885d2095511e01d80c0a5df1f3c99692ef248a41f441981d310864d546f08de5038a572c8f5901723ea3a44a34882b1d16060c74b817f288a511c08783ab07721f946b18fdd107252dc7a98f230fee3c2a9c3d58f270d4d569aa907d10654d566f28de126aa3af44185355a6aa41f40e581bb24014d569aa94370e9653ec2a75251a0fa072c0dd9200a6ab07146f28de11d7a20c40a594691dc14b1e26c92c6a70f4cb4913505f8076417c9c354fd907a208ca7e53dfa0fa06ec0a5908f27be3a22721c35127413f7e7bb8528a52729445298a4925264aba79cc51f09063c129e6cde51bc23af2a83c4d70ad64742987c351108539ce32d8e729d5b51ac9fb932d21ca3e2c41e8f3d1d5a210c9878811243d3ab6872946b27ee20f479e852d0a6214e475684d706a220f4aa48fed243e2044a248839251646f4a834eada1ca51ac9fb883d1e7a3dec41583512a923fb490f8ead28fa20449e68838a8d715e4ae5910928d63ce40e981cb108a1f247c6546b8a7251aa79ccf390af2572c8848fdf1c861f249aa92509fbf572c7ef88450eea1d1c70a883c9c87135c7a28f7b10563a442bc95cb221217247218dff24761dd4a85874720fa211490491f9107a5394997883b29a2531c7458541242e475c08890dd1bea3f4c9128637236937d66fa8df31f55390e7a295cb25ce3e2a79cc4d71e8a43942bc95cb22123ce479b8dff1c8638b43c688451e863f7a7a2c57922e9390e2bc91090baa49440e688450f1a1f547218f8b2a9951ae88485d524a21f4c9aa4e5390724f9618b93e4ab9741f49004cdb99b60bbc41c907d1066071498d9201221247e41a891872b0a20bc86995cb2a9249e4a68932f1f1a51441b2932310764b9c9db916eab970d4483e8833038a4c6cac2882f21a6461c66d82ef1072480488491f92b96394c88a8e851fca20ac2cc810f204a3444a729225287a3c9432d883b28d63f0c05c914328fa0f0c1a254e5a1ca53947a293c91f15394e83e8833038a561441782ef10720b9c16f835124e63abc7c78e5f072a0ef4aab83451e4a476c3f287db24623e3429d93f724b208b441d92df286e185c30a8e531e6e3af47008793245d336e83e8833038a4c6c90083512b963a6c66d88452b0a20bc8698f591fe248949619115238d3d661a8907d1066071498d8e9b19b62114ac2882f21a6461c90091092b9620e49ee828d07263c8c1b183c31eb220ac9d891151d5e0d1c1a58823227d3d6641c828d105e4c6c8da803b107648ac86b943728224cbc7ac923b1f6a42cc0608e3708fa392c7cc9511221d3a6eaa48ea1202e4cbca79882a99b741f441981c526360d447f68f251fe220e49ee828d10220e4c90f86c519b620ac8da803b1d36) (ReplayFast.packedGroup 6 0x20cc8fb937b0a9d55161a8947910664df49bd90dea6bb473c2e094689e6748c42ac91cf2b1e3ccaa61c35126fa3cfc9928526a5a33cfc7a7947910664b44a6194bb26ba20acaa293bf038a3e0aaa2d479106607149be54c3a8f220cca6181c526f9530ea3c8833038a20bc27c8f6b10764b4479f947910663d3c8fb937b06a2437c992851f26324674a6195450eca1fa418b8f1124d54b4641780831056563c96884f9293650646c9549ba8f220cc0e2937ca5a33cfca3c8833010620ac96881c526f93cfea3c8833038a47e4ab591f69e6750cc4154f4fa8f220cc7a781c523f255ac8fb4f4fa8f220cc7a781b71e6647da7a7d47910663a147a781c523f247dc79f949b221244a4417939b108a4decabb512989ae20c42bc8f45299a1f0c3c4912922193d3e40c883ca96b530ca5a505590664804ac2910921ad50ce83e8833038a0d4493a9432a00b1d0c802556d8a8255b267fc7730c3a46daa1fc1bb20fa20ca9c3d07d111a47e270bd58f09b2385aa58c1bb29614d566f28ddf1bce21143e492fca25744f47c594b9225538969e694bf1c493b96ac78ee4a2eb135c8ba505f8eda443a995d437265620ea702c3171fb93896a1b8e249e774eeca5c4e439c8641f44194e439c86549c79d542d907a202c7e84f3b9e76210ca1683671c0a417c8fe93551076074c721883d270e37946f0943f1d22450c05680b9235a39641458e3d19fe503c41c905510163f4267fc82b02c200440d28cff1f8550b670288451e76210c7219355107620f49c3882b236a202c7e8cde11bd23f4441e4f3b907a3ceca168839278e1afc6f08de91e9e380c7218e05265a52dc8ed86510cba50d44228de5287e41f426b87211aee0714ac2858d1c36404ca4492471b1650eaa16ce431e7638149968de11bca50b4a7d84d7287e3ed4ac193871d2220ac01d8e852a4e5024888918b051a40c2a16d42d038a572aa16c1d3108a50d6a1a905fa0be20f290bc52d0be2491282fce05265a390c72c9583270e20ac82f8839242e50b44218e431c0a4cb4ac19387105639649aa883b1f0e40bc142828b1c7a46ec4058e431c0a4e1c415932d2b0639649aa883b1f0e40bc1429047018e00e4a838833108a071467452179c8638149969583285a210c9c3882b1cb24d5441d8f87205e0a141458e3d2376411c06380392a0e20cc8c58de11bd2485c90281d32552211290bce431c0a4cb4ac1942d10864e1c4158e5926aa20ec7c3902f050a0a2c71e91bb208e031c01c950710664e6490b87190e1e38b40e28e05265a3c7496d8845221241029ccc83303764e6290bce431c0a4cb4ac1942d10864e1c4158e5926aa20ec7c3902f050a411c06384d7242d50b67218e05270e20ac996958326aa20ec72c942d0d3e1c8479d8e85010607148188feb1f0e55ec06353879ef64e1aa1acde11bd220f479e942d1e763814996935510763794a688fc7287e405c90f94351d1620e4748882b23160ab41058ec10076502c6829342a2234d5441d8e59018246e415691109e77206441e542da0fa20ca702ce0520fa20ca702ce431c0a20ac7bd958f1d1138167218e051ef6563c7444e059062072c0dd8e05107a50b483e8f3b10864d5441d8e591bc237a4670918b0d3e232c83c883901ee07fc9bb88451e7a488c79290091f0235b4ad8839f23c63a440429047014a48e469f952d05d23902a96c8310396056ca968d070349478e418839f26aa20ec0ff8e591bc2379406091b9055a3b048f18e41074e056c9009081203a337468d8e8b21b647d46899256ab633cec4218831039606ec41e8ce10d3e462c9aa883b107207fca1688cb1bc237a49bb88451e7a488c79290091f0235b472c8e0520f203c498d80c1237202641568ec12b623994a688e8b23ba45246bc55b1906256c492a8e41026635ea9bbd35510763cec421883d19c21a7c41c81ff1cb23814a16918b20f2232c98d8831037641f46fd839901e220e40e58e05107a4d5441d8e591bc237a406091b901320ab476093771e7a488c79290091f0235b48998e6529a23a2c8ee9149268544cead892551c82344c6bd537790724d5441d8e591062072c0dd8e05018246e41568ec10732390c6f08de526ee44cc8fa8f2525aa402481392551a1a063c785537790724d5441d8e591062072c0dd8e05018246e41568ec107323a2c8ee91492685338641881bb107a50b483e8f3b1086390c9aa883b1cb237846f28de92a1621141cc8ce91bf603dc0788ce11d224ddc90f91db1e9e42848448f252a023a2c7918d17246a42d4390883903fe40248ec8f7119a63d8a9bbc83d1e7620644214ce190623cec421950b108a0e640dd81cb1bc2379491c92d50296409a702c83d1e76210c72186a52b06381440c921ea85b20c40dd81cb1e76390c83e88432af653ec9005343907620e41278d799f0235e49a15583ab2648e279dc8311e76494483e88329f8f52dca854f3b9e763f1c41850f7822e43da7e3cfc70732211441e880b1bc237a4954958328593cee7e394fb1e76390c26b814519c2390c9aa883b1bc237a43b48fe5105620f440c87e9236a1ce43a3958326ee3eb2670ce431fca20ac41e8fc71062072c0dd8ce1108a53a48d88367065e0d34875815b1a3133864059355107637846f4958323693cee7219355107639647048e031fca48e44158e912b26)) (q (ReplayFast.packedGroup 6 0x20ac9c4811924ee53cc7e394b725c63c6c9e391db10761b3c3628f2528fa197491695a907020e1c14280ad2aa60d248ad81e31f961e04af68f2b218e3e627e5cea51f96545471e55a9907a336c40894791f8e52dc8ed8f2525c651f481c8e9106a205e40bf91cf249e20ac9c492772b523c6c41d922d222a546c08c8d7d24e654546bf834529f6397c9d3882f1f0e4c640604d7f90660cdc6bf92012212543ca9180c0aa1f007400d92429afb336ca5b8f1b10760d441c9834922b635bc6be8e4124d6397ca87882f274f4e9ca4f4fc799b640e441e88111d220d44927882b02f2546c88a8839236a0bbc146883b07263c547928ff29e2b3bf46ba8eaf1e2a456c7fa5277a49e20ac1a890391d2220f466d88111cb249dc7e38f270d7a20e48c5922300760bbc9e88f2520120e4c74d8d43040a4d84418524fa0723a441a8883d19b6204488a92f12b1e3f1c79386bd1072462c91182ef1e4a0e4c9278ed329f64a32769c351107a336c4089479106640e474892f11bca3b944188e5902f2546c7e38f2723161af49118f252b1e493c7698ff510753b4e1a8883905de0e4c18b952f1da6456c9b1851f1a7e3d1c7b2524f907a204479386bd24461ecc3af924ea07340e41a8883d19b62044a3c88332a623f744159433239e52d441c94b725c63c6c83b93c723b620ec36780f101ee020c792947d29a605e488a948b29f615a49009513263a42f4a0291091d124934aa785411c8a490ca6492e1002e069c723548ba96a20e441e8cdb102252dc8ed865d20720d447ee882b29164c949e386cf20ee50cc8e78d9124723eb4af6882f029620c43e48db89f5b431c7d654b5a0723f74415948b2866473c6c8923906a2336ca3c82ef051a00ec99283931e4652d44178fc91b3248ac2938d8b22c651146cb92830bf24934a79c83d1022537483b94f2a50720bc41e88111b564a0c6db911d0c72367c8da95ed29ba20ea88ec83d10223fb434d94fea2c720bc27c8f23107a336c4089479106648048b19109078e46d46d59283223a20eca5c9003255236dca6e87c30cb21db480a522b906653ec2849201221248aa6ccc82f107a336c40894791066147ca4494bb0ada48048b19109236a4a0c41d8db729ba50dc85b8d99216552d681c835128f20bbc14683931fba20aca459325010650cc0c4818f24024f44a7d94b50a3d3eb66cb8554a9170d448744fddab1e3a226c8cd9120720d4441e8cdb10221f8418c92392afe3a24745958f218e52ac2a5882b2866473c98d93891fba41dc9e386cf2bda20bc87a8db89fbb40e4415943310760d4441c82ef049e3f740ff803b23ca0ab4699948a9b231534744548b905638f4a57948aa07320f466d88112a6240e4793957f107651e441983511d0a0c5c7f292391d12487c8ed95df1056364474594ab1bb21b3c36291e529a63eb476991750f86433c6d98f230f0238fc4178e552a2e46e47a594c72002078c9218d9d217a52ec98d91b5021e448a7d6c83d19b62044abf883b1fca20ac97191b4a07320f4abf883b0d3e3f948da882aa3cb20ec93582a723c9367627f84f51091336e41e881919b5403e26b900e99b7336c74288451b3a51e4419918729f607341cc883d09ae360481c882f1f5a390c1b3814b20361fa4805925d1c724d1c0948da71cb6543281cd479108a20cc6ce9187028a2114a3c88331b3a07348c394fb19b6135c6c090df1d0a1fa471c90391cb651e44228833230e53ec0e6839906a23f6493190b1077a50dc2e4883b24d60ab4a5981391e2e565a71cd479106638e485850dfa9f605143a387392071336e4228d9d28f2461ca7d835120f620bc66d90df0e8e1ce485d8f372a3a568286fcd9d28f221141a88833230e53ec0e6839921be054c0aa931b1f063b549d98ff5105620ec08c90eb06c60d94757916e99b751e44228833028a461a6cecd9d1d0a20c4a3c8833108a20f466d90e50b2651cc979910f243e53946fc9055240151ce6ce9479106620c47428cdb0b1a51cc98b87e8a8e73674a3c883310623a1466d859321ca44f441e8f110f9e402ca5c901b243e20bca39946b20ab41543e14cdb89ae4d1e9a38f451f5a1fa26ced31b108a20c46ce8cdb10793676422883128f220cc7c1835102fe3674a8d91152a6220f4a7d81e31fea20ec82a93bf296e4d148da882aa77f546c418921f23b637643e18f231bf23b944158119277e4e24714851f1b3e46743f08dc5261146763f48f1121d54156a7d8d809b3b473ca8d94790f4a1ec43d987670fbe1d943f3921f23b636746ec905529f6546c096919d25da20ba82ac8332b964154ab88dcca33b149c27c919ca5db561497694fb288a50ec2938d8b0a3d54c6a3c9531107a206479f9479106620f4a618831036e4cdc7f391f7108a4b44a669239227244246d18def1e7a4f6aa66d47910663cfca6188311e524cdc7f381b723ee4b4489c883d0f864de4415958f1c2e533491352d1a2724424422883d223a36aca5c87c325a21d9c97e52d18fbe1f0aa61d479106607141a8932529864b44a3c8833273a47dc884937d1c863cfc7a7883d26aa3ccca5f94b50a3d3ccea3c8833266e4df48fb910906a24e744228fd90f923ccc0e891f91a2a4d049ae8f8d221e3954aa2818726f63a2cac79437105620ec98d8f831a4e031c71e8035003a0a9c8df537ba8f2) (ReplayFast.packedGroup 6 0x48e29e2d07d28f24b3c41e93df105e50543c09235267e5154a41869b287e4f1429394fb1b5e48029e2d07d28f2505441e938d27be20bc3c092350d261a6ca1f93c529f615b490094dd2446442485b8f3d1b464a9a9e2d479259e4f7c4178f3709f2504427b9415107a4e343c09235267e5154a418fc9287e4f1441595cd29ba40529e2ce5f107a1a7c41c918b1d0a50dc04193c5250e155472094dd109238ec1708e99211940162b786570a4e13ac8024e07a7be20bc41e941525321e04a1b8e072a16487c7a986c51f31381ea0a9453a3161c8441c8f770e1a42d441e943727764cbca2994b91e4a381caec851309b23c4c9f5882b0e763dca94cd29928f241f4a1f8845039a480294cd479287e20f442281cd07325054a1b94fb25324eec99794a11be2430c92a94b302a63e4c72a8f8f1c7e3cec90686c9243d5476a8e91d0a82b206441e4deb9bd6147a978d45523f6234c8a74fdf9fbe147a91bc7811ea54f7ea3c94370e964f7a99cc83d20323c6a70ed18b1c3a3c6c41c53dda7ba48fc41c918b1e354b3e83e9479287e4b3c42281cd26714b3ea3c92cf246e20f470e8839231605147378ff11fd948de967930f29313cb698794989b5736ac422532ba8f241f4a1f8cdb22724802aacc78124694b3e83e9479259e20f4a1f9559265620eca1b921f028a37ec9009251108a442489c950b1e5a51547429235290643a47bb851d105648dc9789414a65751e4a1f932b108a3cb48338781246a05147295067a8f241f47429455105e072c8338f89025a480a796d07d28f250fc796920122723d4a796c14528f14cae83e9479287e073499c52cfa0fa51e4a1f92cf108a073499c4f89905e5154742906721ea049c0b380a51f114b3e967883d118e20e4022918b26563cb428b851b1fb24b02995c8c71072232c9958f3b1c8620bc90a933ea59f20f4aac91db20fa51e441e943f11961a6c9678f770f5205149008daf9b5e488a967d07d28f250fc9678845039a4ce2967d07d28f220f434f88390d36232ca1f814524a248044179139267e5154742948321d2488c9958daf1e7a143c9674dab9b56523aaacd07d287e5564408905aa8bb51e40db945c9a6720e401f944d03fe34ca74ed3af228540eeac88e40a70b377c6f3883d0cb620549c24cdb99b640ea91accdb246948ce66d9232a063336c81851fb99b647ea7a9ccdb1ea54b961b68842aa730d8c42153af86ca210aa95c287108537d6142884299fb0df44214edb85d6210a866c3671085398616f88429cdf0bc442151898516210a70ec28d1085353e1738842aab750fcaad4d699ad2353a7dec0391f794fae02293ea9bb7376c41e55919fa256429f1cfd127c55276a4e88429c0b381441d54db855a536a739ce73107937b66f68e1ca04b3f4481251ddab1e4772724c3fd1c913c5678a91891cdd458678a9160a2ff3cac8bf8e609f6f3cac7db8e609cdf3c5473790cc9da33b4476d4fbf9f7e3b6a8bdcf2b22f556d679595b4a2fb3cac8be525b9e56496aa20d4551d0a05e27e8c1c528f140a6a1b90289ce739cc40a8fd0a8a351e40e981cd221215e478883bf28a2510467e93f509ee13c46fa883925164892809d07d28f2135c8c394fb202654ac9d795391fb213e486f92e49be351e441881cd0746035492a4df79bee37c4a715087ab1e421a949c4d723a2148c2b690b69bc34eec80c4de59bca37847219293105d474626b91d09ca71c847294ef19e563bc2782ccdb1e094cfe66d933eaacf336cab3876d1d3944ae4088cdb225645d2ac8c1192b214f8e087814d20494d56422881126a954aea3c923b20254f9699293e5107a490467a53e5a0fa51e49928f2329f6480441e910919ea1c5c390870d10724f9441d94371faa54ac9f187e124a20624937817e99eb336c7918cf502f23a1481d88cb23f541ce3af91da99eb020c087811919ea41cc01d8839296e35aa67ac1112a363c8c66d8cf5103248d267ac83b19ea3c8c66d8693119640ec89b907d19b640ec41794371fea1f9c9978f99206e368491593d51b2e36fc32790b7297533d6a1b8e431ad64eeca5c4d6b9e46336c40c9234a0e73c8c66d9073103248d2839cf2319b6462c34f86a5119620e4060903b1a863a148398e411ad633d2aa1d543108541cea9795151c7a44148398cf3018140e63b391ea9e2b327c66d8ca0a60735a498154db86ba536a9afc81d0fd13a967528e3ca52720c42f68cfc9daf3b5c9494f2ba0fa2cd2a3cd07d10655356872913d29a94f2e18c9323279615427d4c1111dca20aa739d0191ce539ae79e86c5223f447c8f553ff9bce4ffa8bdd17b1cd539ee73d9167159a43ec8c08ad7159242e47748a3b1f51375ea1f8dd6a22b152c3f44cdb99b641f40e2883299b70d4466d91151056563c7444cdba22a20ac41e8cdb102251e43da8f2725e1445688a883b28f241a4a3c87ab0f6220f466d88111e564d7a88ac83d19b6204497d8839051a020c41e8cdb102251e485a83930f6a476c79292fb286e487c36290a102f24454a8d8f14a8f320f466d881128f220cc81c8e9106a254c487295931ef644f441594ff25523cf4792918b0d3e52e441c91b51cb20bbc9e8803b269e20ec1c98efd1d36350c804932f1aea20c41028e092ab638f46b38ceeaa630d4481c8e91107a336c4089479106654c40bc951b249e)))) (q (q (q (ReplayFast.packedGroup 6 0x20ac2a0944d1e5a54a2a3acfd12afe20eca3a8edaa97b20ec93591e5072e3c94a5e4edba55a20ac08890f1260a43dc76d93832b0606029c1c82f029e4e0aa3ad0f71fa243c4a3a92ad21aa4c6c41585452a764e229c1cfd1105e05349c195151c7a39bc69a53878d4a206481850f7a1ee02eca2a930f21ee3f449c393112ad647da988c83d2316206481850f7a61e3f4498290f7216a1c7438b87210e1a38b441c95251ed620ec9888dd11c2e3a6441550f7a8aa4c3c41e86a5103240c276dcedb21ed43c698790f12b264914a9292f909ae5124a2288392a9a1ce493850f1a48a549498790f12b36546ca5485572b5615643f0958f10560444087811910ba05fc8e79247265a519c9fb8dd9252e3a726ecc7410fca473cac7882b1d164c3c982883d2332487c8ed8f251bb247949de8527216a48fc1a490331f1e38f4422814f1d1a20ba94bc5ed235a20baacdd59b25324c3c94b4e9d908a34d49d78e9d1a620cdc95150f1ab364a6498792971c1620ec967930f2a4a4c14a8d85592b1e20ac42e817f02aa06b46f5916f080234d4ad18838ab374c3ca92959b259e06ac0bf818110ba546c878882aab374914884930f260a52a4a2c81790302566c67692311dc25324788883b108a45bc9d78e9d1a6a34c419b920aa9534c3c922951b288a1f84a549231289620aa922ce5b2212491498792e7279a3be4a54882f10564f7c42e884502fe1f248e79230a79b06ac0bf885d295220aa77cd51b2a4a52a4415885d0aae434c77c52e7a48a4c3c72d9109260a51640bc81812b3606ac67692311dc2532478892e7107621148b793af228149169228839261e5122922d5252ac63cb620080bb1e5a4742a92d4fb2a4a396c922930f279a1a9441e53cda61e4424a2a91b3279a20ec72987db20614f36a1b93cd21aa47d42e18f00a48b53ec72d91092a4a5154982930f0ade22fc41e86a528f24914918932d23f24b0491d8e5310763fcc712881124424f7c42251f9a39e4c3c41e86a528aa0d6ca9391f9260a4bc48fd88451e4635cc3c485a301764a3c7128ee5297e121c41d882b08024c44087883911363e72a92d4fb2a4a49d42b792e729f652a4415927d108a445641e880b222a3df293ece5b22123fecac29231105e434c42e927ca5cf558c72d93050f924b9c78488450fb620f48cc91db1e4a0d141e180bb228549d6a7d8e5b0fbe52a441591091d0a44dc91881ab24e95496a7d8e5b22123fac982883d0d4a5494a3c8ddf24621f6c9ec90309bbf20f435291cf28ee55fc41d8e53206220444229585105e02d486954799c1644e441d8e5323f55496a7d8e5b22121f7ca54882b226e48c48478fff22725494a3c88449b2720c429685f124614dbe9b7883aa79749fca3a5305a60a0edc7e893cb105e364ca7d83172646561441d88451c4a379c6ef90d528b251dc6818eaf290252726c9c3191b2620ac7e883b7264655e2ac1ce85201e1704ac15275a4ea06029e5d3cb062e20ea9e5cfd1076e4c949e594371fa20edc7ec94fb1cb6062ca3b8e88a7974c149e68fd1076e4c947ec94fb1cb638948848de71bbe11d49e58dff2502435c91d94111e4637f46f993f529c54f2e7e883b7239e51dc9e555658d2e1dfc91a53059e3620c29dac3190e2e1c34716932327a93c6e18b8e0b107541ee0419591287e0e84aad8d61231237d49b14e0b9c1620e4a1b874b107a41ec422880b1e364ed49e352d7880202ec7948dea9c1750549879448a0f750548c394fb261e50dca1f8ee128f6153a7d7c71d101e4cfaa3cc6a5102248d286fd0df28f15396a7294789e573cac7d74e1b9c3651e283ed07d20f53ab67569478a96352c4a3c4f299e5251e28c3d07d230d49469289478a73341f49cc5139a27251e27fdd07d1ff5513ea279478a40341f490050439e56410aabbd57728f137466e89478a7434e84a3c51f9a0fa47e2ab8d57128f1561683e95849c433884a3c516d9e5645b2a41d48328f14e6e83e939aab2b3cacaca55a5ab4a51e2973d2e728f135ce83e8d72aa5341f4a945489a91251e27f3d07d1fcd5346a689478a4ff0714a3c5109a21251e28fbd07d23ed399e83e91f8a36746cca3c54079e56501a852cf2b2149466e795919aa11f41f48474fe9a0fa3fa27e6cfcd28f13ffe0e69478a00b051ca3c54bb828651e2855c0f728f137ee0789478a69f06dca3c52fb839651e2995c1e328f14f7e0e994789cb741f49005563a0fa47e294cd07d23ed4be60a29478a82350dca0885090a0a153aa0ac83d282a4be494c83132ac6396c9608ff29cb741f4a3c9563259e20f497c92990626396ca0a93df105e50fc99594551d0a1f7c97d8839269e20ac26c92011bf644e48558845297640142758ffeaac74be494c8313282a53ec1ad8ff525f6558ca8d8e66a5f351e4a0a92cf27be20bca1b943f25f253ec8f7927f1c161c343c384f925ae4c1466d852710565154a8d80832ac94be6a3c883d286e572c0e69139108a3ed486a93bb29724be46f78f52a5334a649e294fb1c0d4f1638b94150eca4caa703d29909b63fd294cd479282a20f49ef882f25321e04703933f246a51547429483278a1b54a5d8f371c6653ec7fa4e33a0fa51e4a1f8dfb1c664802a5dd07d28f24b3c41e93df282a48d4a4186930d3650fc29394bb29f648ac6fd9201239e44240bf8dab1d22) (ReplayFast.packedGroup 6 0x5348b59143299638f470e8e412a2a20ea9d1cfd124224e8ca7d9325281e2114a108e910106421c41583f90a3e452c31a8feca7472b5456b95631cb6065c0c59143016605fa908cfd1264a2b54a07884515ae4844a7d8e5b211e442441885791e8a1f247569230a4232b54a0788451d0a50847e8932515ae20f47218deb26ea16842d485a70b323e2c3628691242218cc7f6540f95aa503c9d18838a81f4334a0753a39fa22b549ef958529f64334a10931b261e4c948fe9279216a147c1fc882b27c6355e98791fd107a532c19b94d71aae0e549d1880b243d421e41584d9210d469e7df90b9147629445348eeb158a46a48d38ce515a9443e418910f23d638fc6d291f49cd720c43e4883d10164f1c3fd8e6a9d4b20bca0690cd1d4939be9878fd11c7a441497b5499a8fa20f29a9cd4f062a4d4aa10d30f1fa220f4a10944910724be4ab19499016602e4737945724023fc4a9c8fed108954e673791fd2a720f0c8a3834722ae3abc6848130a843508441c95571cde515aa2dca5f2946516aa2cd45910624b3cac99305261e4e64417883d289220e43508401287e520c96b92d31bd6450ca7d8f291e4648048c380b5221221140bf8fed239e194486b8d55090247caac9c83d260a516441892cf2b264c3ca2488392022100435091d1090e53ec2b49251230e20bc42295550ca23fb29ccd459106250fc87a80b527314c16a2c8831107a4c1474286a5287e3a24a7d94791cb53a26982883d2b263a2426b8e8528124e1a982c83d0d4a51644189305227240847ff8845102255ac6d65021a2721c8485a945910624b3ca1f9201253253ec05d8e0b204220ec74c882aa27320f440c883d0d4a516441892cf287e48d48a790312272476c90f8f251bf220ac90094fb204137e66fc8f2328b220c498293a1105e1e044228e1b29621b043b394bf2a9e3bbc7058d2b1ea151667e89459107249fc390883d29ce43dc956882b21d2399ca2c8839255a20ac89b927f21ee10046ef90a328f6147ca7d95252b96150488491f5221e39f4ac293549bbf516441c840121ee4354992851f0a825492733d38724fd539ea2c883924fe43dc742883d0e42539c7338ddf201d5166a2c90f7260a4ab441581191d8d5166a2c882b21b2563c86a5459a8b254ec7e8927f21ee4c142b7871d107a53f4352882310763c2475e92ab227e487c8ed875f0cc244c474594bd219e559c17a8d32aacf155c35292351bf23f7cab383f11c7e1afca1d50cf9fa243dca8d947b219d516641e8fd124fe5164a8d94ab28de1c5c386945f1c5a5492a37d4ab265e51bc7248e25286e55fca2c8111021e546c93f86a5260a500ca7d94892b4a47bc29383f108fe14b43c28e2b1a1d500e7e895cb280644247c79354a95755fc851953b28b2043ca8d927f1fa243dc982883b049e52ac74591f51f6a443c72b8fc5216a0b8472084852a5e54547e694af1f1e38d44224fc58692456c7e28f8f1b02559442254aba60a20ec12781ff2afe5164088810f2a3649fc92190bd29f612147ef557fa8b20444087951b24fe1a94982957f21aa20ec74594ab03fe093c9219239217a519ca7d90711fbe3d1c1f89427216a0b842938e411cbe20649c387651d561f9c90f90390d86401aa13d427069151668678fd121ee5162867d01101064772a9dd27f1d0a564c87b84d7201e54ec7e890cf0b0620bc41e86a52afe435441d8e8b010600eca97919927ca48e4ac18f4b0b8a16e4a9293df27a621144089030a47f48fc6b091ca9c6b20bc2f68e911c6a434c966527fa1ee4c1493f8e8b2b1e50dc415883b26fe3f44784919921e2560c9e593f503fe568c994824f1ea234d41a49243278635bc9b853cba79620f487b927f286e3f4487895830a92150429c852d0a623a2c78491992b1e20ac41c8401237a48f44178e431bda48e482e8e3f1caa46b4a57d4af280238f282ec8390d4250dc41d94ab1d1643dc72b905d241e4754a638f2526823d4471e4deda4fe3f4487885390a8214c46f6537f9fa243dc93f8e8b286e20ec7849199279615bcac7882b21e214c429c854526fe560ca9594771c7a52bc67c817ea8ef4f2c878883d21ee49fca3b92390b8e16eca33856f0a8a14c429c937f0a4e52ac86391411e464ebc9728845213e40fc4175477a79643c4298853926fe49fc2a290f71d1650dc41d8f09233215bcac7882b1d22564ca3b935d2a5633e471e8e57297e390c41795bf0a3e20e423f93f51e464ebc69490d6a33320f49828e59233252f267cc82b19f256fc28f88391e8e5722a95d4db2a56335441c527f907a43547da8e35233249fc87b8ffd10763a542b78f7f0eba41ca7fec83d21aa49fc87885390a5a14c487b8fb5297e38d48cc932f1c923f5c7fe9475289220e2a3ad1bd2892449a74ac83d21aa49fcac990f10a7214c486c882b21ee51640878e912b223ed471a9199297e4c148fa85bb0b8e3a5441c8401237a51d46fb943ca8eb4c1487b883d21aa564c86c882b1d22564493f9459021e43c48fa85bb0b8e3a5441c85390a5a14c47da94bf1c6a4664a3a8dec9d2b4fd4ad1824f1e460d247c78e95213d37b69e590f724fe51ec20091bd0a3d51d6a7d856d28ea20e4200905d237a47549078f251bda0d147c79115108951d6ad19462a7973f4487b93cb28ea348c69293351072348487892ad21aa)) (q (ReplayFast.packedGroup 6 0x1f84853914323163fb296cd45901064cb49088fd125b20c643f08dd3286e152441d923128ba41ec8b791db1bea350c93c4dd39fa24c942ac8dd31092365c8fa52d99fa24c942a78ff71ba6155a743cfbf108a20f499692111fa2508438f865b102a4e34743882b010605e4a8d856f0a3e0ffc1f992d90e82155c86387631ba641d44244e87a4223f44a1093251d0d3efe7ff8afd281e4cb455e88312842292485c8ceb272e3efc51d8a5114de54f4564919124b64604ada93a5239e44249088fd1264a52b453b94ed2b2a505c5d0938b289255c47068fb7292e4dbc9ea8ba928a23e8c1df916b299644ba7d1cfff15fa503c9968abd106250845248ceb272e3efc51d8a5114de54f4564919124b64604ada93a529da5654a0b8ba11f4e0c5ca2c944916f63e8c63d94ad2a8630bc9088fd1134e0ef4935916f1d1e056474092af22d2440c8c7919b21c62e747d291a522be56748b98c351c9a46345c89351045a535c6a794cb07860d228d2cafd106252b49cb8e81255e45a4881918f23364694a498ee4a8a30c5ca2c944916f63e8caa1932d157a503c7e889a72842292441580832b2205e46819450a7ab0c5ca2c944916f63e8ca07932d157a50845248ceb272e3efc51d8a5114de54f4564919124b64604ada93a5282e2e84a568fd1264a550c41e9211134e19543a58ff5286e4f547f585311a9a534498d91bd1a0655248e9882b2b225146a6b94511f1e45729b7c831107a20ec32a874b1fea50dc9ea8feb0ada15a49b785370a62534488791bd28ce55248938fd7109145761de8c7b14ee30bc935935122de3a3c5cd915d1dee501c852918d17022e5c77a959d22e630d47268ba9046a425c7fa4e4d985e20f47268c33232639c48b08f15219643f49938fb918614e2e7e893252a86473c41e932d242250842b7938b19f620ac41d80832b2205e468195711fb251448b793b72aad3a1e2b7938aa303460456694ad1d0d47367f691cca25f550ca2883971a0644baac6c3f30a3d3ede9968abd1dba503c7ff8afd1f6e508452490b919d620c4a56958d159a43ecada9179272e3efc51d8a5114de54f4564919124b64e947ad9459242220f4a248b7b1fa230bc4d394ed2b2a505c5b98ba126923a0495791692206463c8cd90e329c22e7460e8c1f1dee0f14364916b1dca3caa9a4ce8f26920e5c6b493030c2a0ef4a4c831725bd4cb69968fe510554cb6996883d1d0a48447e88ed528c21c7c32d856f1fb220743a0935f238250ac84593c70fde347c41d88451ca2550c8b754619daa5184422932d1d0a48447e8942127ba53ec84e883b1fb24d4c41e880b285a4f1c3628f8b247242846d98598a14320f440593c70d8a4284863942d1f161b3c83b94fb2032400c79e91b719fe18d431b92930a4a20bc9de91ad0aae55dcad9916f29424cac83553dd9daa5184422921127ba0c5c99192a510764eec99c53dd9daa5184422883d1fa24f7499680831d0a48441de880b285a4f1c84586c510763e2c91c954f0b32473c6d9902520323cf495b810f236e42f4a6392429dab020c7e88ed4a8c320f490894611076382ca1b8831213a53ec86a8fb51bc143567e88e5b21aa5394a1e546194ee5164aa1944916f64cb40418c2f2422503c7e889a72842292418b9353077a49ac8b782ad1d4a518497b94d921723b4474094d71f1e33ac7f28a3b255e528c9a8916722ba29448cb8a6d23063b6487c90c51dda3bac5638acf235243ec8be91a122fe45ecaca9179274a505c5b98f5b173e404c7a2918b062e3fec7ff8fe92976355c6fd80b919fa43841a45013a6a651640418fd12a864cb418b916f25ee535c9a883bd055a536453b94211492269c9358ea52172528c8c1940f28c23b4451d8a511d024abc8cb8eeb24223f948ae90c5158e46a48be8ceb22ce29b47768acf21f645ec9d28b9f1db245fc8bc8f5b21f24684aca8b73282e51245bd8c2f275a3d147fd901329f6437ca4a8fbd2642531c9e080c09e8b2e6c77b8fa318f620c457e8f4523364394a6a90e3275639ac86591611ce24654a6f8ba9234a50dca498fb31f2d4cb69088fd128424c949968de52a860e5c7528deb26ea504441d935328a239bc8c494da9bcb020c41e9211108a379432d9029102a20ec7398fed2856416489e918b23d6358441893532ab53796422932d1fa24c949088fd91bca3c447e88083030a4cb49928fd9242250847f293dd1cc239049f18d11105e3ef46f593751f86504441d4e619cc235848fe918b1ade577c1a453dd9a9e4d4c9ee883a9b070624a658e409bcb4cb47e893251fb2211408781191bca48fc720918b1cc247f46b783491e4a3fb26f2d32d1fa24c947ec92111e232114788839f1bca20c46c18de31bce44f48f54d839b0620f442293392032577c1d89080a65b3c4404192111fa253ec2b78e5b22124cb4812810f023251444228ff1073e4ffc8424ff1907a48fc720918b1cc23fc47f65451872a535a842cf11107a379499c901910760c5caef9084a65b3f44a7d8e5b221215bc41e8f11010648448e781a9106248c47c68541265a552486a8f8b1cae51444228fed1d5a3c947f8947d105e353c9f19084a8a3439441e8fd11cb60e5ca7294511d4b20bc9ef8ea4a423512441c4d439a860302a07d30f289220e4a07884515aa3f448d6949d24224d049d1817f1c5e) (ReplayFast.packedGroup 6 0x20f43628ee51056577c0a592fb261e211441e8811269e337c8fb8d8129f648028fbd34f25f647dc855814b261e211441e941510762044aac8de721ea4e84919835d1e363c8cae594cf205a52ec1538ec29b5736aca2e5559aab24c3aa2ed30f282a3a44a2a8e8528ba4d3c992930f108a43d43c08811246a1c8441c883b049e3ddc38e90b5259e3c6c6eb8e532a5e0d249b1915b1ec655aca5d90051cae4fac6f594091d3240247b291f71056531c68e82131bf6487c7f68ddb1e4e4bfc1fa9207108e1b3c82892392ba2365406991852a1143d67429455269e20bc98d90f49d2321149878811246e20bc92894fb269e20bc0a58cdf261e36048185237a46e4c3a6d5c845261e204434f88391b56382c41d8e9106b647c44178faf267e42d438b8f1b049e456c1a4929121221b54a5251f1a61e1a7c7058e911c8652e478d8db1907620e412783b927763a2cac7901d1055414641c824f1d3220acac792ff20a236c48f84e91908a4c3c6d5869f10721a4c408934f264a3a44a8e882f1c8652e47c585991b6648e2a8ed30f108a382c41d92cf1f5e4cfc85a951d1e36518a748c845261e36ac34f88390d4a382c41d952f231620449a78e9102fe43d48e7882f0f023ebc99f90b51eee3c6c1278dd722b64fac914931f01813a46987934f264a21146d58e0b10764b3c34f88390d36462c4088e91010620acac7907d105e1e047d7933f216a3ddc78d824f22b641449fd8fdf0bee17e491c8ddb07de0fd47644daba8aa3a146d5907d105d36ae987934f28aa4c943d187af1d0a21144088dab1c8643d49d094b91d2220ac9678fc924a2522491c8ddb07de0fd49644daba61e1a9434f8839231636ac415808300760304a2a8e85107200ec9a78e0b107654bc0ff93631a823da26d5d30f269e21146d591090bf24b3c98791f72b1e515499287a30f5e1a4c422881129a2376c7cc8e5b19c653eca4483f52bd936ae34d8693108a20bc3c088111b56405a6f3d30f1d0a40c2960d2c110794bf6418884510224bf46f3911ea5834c3c72992c11fe620ea987d30f281e3f44a2c89a7284229249968abd1f0a20bc9c891ad26823b449c28c7b28923a948828e3d108a3eec0bc817f21ea45ac8c4951b029a20c457e8189031a42bc91f93971cb628c46a794a31d0253ec41e8c2f255e4a5476b8a77264e45a4a76916d1cf657048c191032b2a39b4ada917d231e505c5b99161274a466c5d08e711fea20ec5d493512b9d51267c2882f2892390c99692111fa24f7c88492fb264a4c6c0bf949d1cbe54549b7549d9f0a20bca4e814d1b054f7e9ef8f85105e527499692111fa2396ca7d883d264a37d4405931b278e05fc36293b9029a40ec41553df9f0a20bc7e8884527be56141cb91b0a70b4cb47e88f85105e4d048d69211107a196c9c2884527be3a948d790cd281a0e5c8c58f07239a575c9125385907a205490893852316420a9c2d0af107a20547c2882f1c8648449c28fd1067e396c8479109236639cca15911f10613e169088f851fa23efc72d833f1d42555a7c2cf8510565084a2c8fd1265a3efc72d93ad02f2546c0bf8d0329f656449b9923f1e8e350c0608cf31bea38f4a6d8ff5107537d6a8a8ff510755646a108fd124224cb47df8e5b275a05e4a8d8f85105653ec8a1959102fe473c681918b231237d46ab88451c3a39849b1883a9aaf3f4494c80b91bea46248c5882b1cb653ec99681792a36450ca5d959102fe340c6fd8d57225e3e3c67e83491c460ef4870916e9cc320c441e8fed1cc217b43e48e412462364c7c68e5f0a624a2c8de958c9f0b50847e89211265a3efc72d93ad02f2546ca7d83f92b1e4dcc28f91891bea1c643878f85108a387441d8dcb26c7375c9b14f859fa2396ca7d932d23ea15647c29159106237c49b153ad9fa23efc72d94fb25324844a108083016620ac9d683f9264a147a7dfd32d1fa23efc98d817e9f7f20f49088fd11f7e21149c694fb2ac642e49918f1b28fa20c47f6954929a142e69968abd2842292485c8ceb2212473c7df88451d0e4e34a7d8a7722ce2b3476e940f21f645fc41e8fd118f64c9c7dd8c2f242251644d38e61101650b498d8d4d278e340c36293b9105656447f8945b252a29b47748ac9232245ec8bc94c928ba41ec70581ab034e0ef441d8ba915fe26f4153935122de496c8d38e8f1a864e948d18ef1002a2e7caca8e6d1d8a3e9c5b9916120863b7aa64c83129921f242a185411f321fa29c6cfbf108a20f44058fd1264a3efc422883d242250849c68f250caa51f48439541265a3f44a2c9421242244247df8e87264a4e3441e947d210e020c0bc8d032b22195441d88c70cba19447928845239e4cac9e38dad1fe2544c85e86cf0a3e5454156950f07e6350ca1d93610e8e20c49e794c8aa835164041883b1fa24c9490894212a82513c28f8f47273e031c8c48cf3283a53048b7544fa4221c6438793ad2312513a843c83d118e211441583f92b1e147c31a908723da3f3c954538d9f7e21148849211271a452c7f6544f9fa24c948e79109265a513c7fa883b24d64d849f851438632450a9c6c845271a51647e89325239e4844a10851f07f20ffc1f98f471056020c83b92d9214e350ca1d9143a646153aa1dcfd1265a4c942a78557286e50ec41d883128ba41ec8b74d439bea350c8a150a7908a))) (q (q (ReplayFast.packedGroup 5 0x3fd440c883b259e149c98c854f28321f9c7148cdaa6334c3c7e893252a523fd441d92cf2632149c41e931b1032450c6d58e8b2b1e20ac67a8de7021e0464a2c91fb243e576c3fa883107323ffc8755459905620ec41e94591fa24c3c8c5869f0182536c41c824f03fe47948898f80abb720f4987881923f640c471487e72bb5379e41e8fd1261e47740bc88390d3e379a967c83d26364c3c40c92cf242a20c481886930d3e4bcc7d488391dce5342a94c83d1fa24c3ca948fe726f24c94293881927354de641e930f1032453a7f3cdab1fce20c441e930f0d264de4772882aa73736ac7e8939b105e13e494c91091fce20c49879031246a1f7c3c4859f27e6417c7c651fba46a23448fd4dab908a4c3c41e88111b563a4490f87eb0fbe3d4a748d30f1d221c8441c883d108a204499794531076093caec5453907a4c3c422881128a53a46422930f107a20446d58e910d261a6c91b933f105e390c72d8f8b0fc240d48954e5ba65e4c3c41e8e910d261a6c4228811246e4cfc4178e432972396c8a1869f24a220c47058db120f949466d587c91089396e7218fd129f6396c8849251221d48de3ef8daa9d2321146d5883d0fbe1f247488830a65f4cbc26c882b1fa24c94a2a8cdf108a4c3c41e88111c16052c41d882f246e4cfc8c59068a65f21146d587c9106136ae41e8dab265e211498788111bc61b1490f4de39b564cbc422930f102220c4772882b1bc620bc6d695589bc736ac9978de3261e38544188ee5105621147218e3f1b5a48cc707876d261136b60418fd1108a4c3c40888310e424ed46d68839243e53ec01d8d8127a6546c3f994411ea548ce6d5932f1bc64c3c70a88311c8638fc772882b01062114408921f108a4c3c408932f1bce3f44919817f28aa3c12919c845265e4c3c40891cf27e61fcc3b392329c2b211498788110e1a1df4aac9233105e390c3b38e3ea6134c2470a4de39b5620c46f18de927ee211490b932f261e20449dd91eb25fa36a42f98fe3248e14c429c85451e5e3f44710921f25f21b2c3f987f91fee48cc3b28e2d09fa14946c69212a65f4c3c352869f107220c4979869323164cbc7728e6923ea20ec4158e8b23ba093c74c81ff00764764087811905c23da40608e411af23504678830f2486351ca6d8e3c9b5720f46d5930f108a20f4a0a8811269e1a4c34d92e9105e1e042f693fb1e9a510c27b84f10d961b3c6d1924ca5d320ec987869f1072093c979869b0d26390c974882b062e47d47fc8e8b27420ee480e534fa61e211441e8811269e577c90f534f908a4c3c41e8811269e20bcaac92371eee5154742934b239e1714a3455df908a) (ReplayFast.packedGroup 3 0x20646c052f59fa236aca8d932509ae337c0b692f4a9f73f446d5930f29f6144c7fd95851ca64804418883b22124ed4a1b8fd51e064b0298cd3191b5653ec7fd8fd12b0a20bc41e930f10323fac8fd90310fbe1d943b3942e9fd720f46d594fb1ff620c47e8920122123fac98786930d364bcc88794d11bd255b298cd3192a4e5154a94883d1b563f4498783ab10324c6c8a78cdb0d3e3c8c41c8ff52a36337c8ee91cf29a24eec97994b910623964ab892f5215a52427fad30f107a4c6440c914f0d3e20e4a2a8cdb077254a47fa883b259e149c71494191d16563c702882aa83350642a75319aa5220f47e8930f264a)) (q (ReplayFast.packedGroup 1 0x4fac7058831276a49047b5951b264a337c26c883b06b605b41278fc3069234447c74e0ba9f64c3c39088390e3a42d441e8e0b1e3620ec127834925ea) (ReplayFast.packedGroup 0 0x6d58fd1261e4c6485a871d0e421c3491d883929f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000110022010000000120020001000000000120100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000110022010000000120020001000000000120100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000110022010000000120020001000000000120100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 96, 113, 125, 128, 160, 169, 173, 184, 188, 220, 253] 0x2000000010000000110022010000000120020001000000000120100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
