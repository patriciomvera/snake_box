import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0xba16c2681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb0d5a2b2)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x106a0b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe9dcc252)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b42682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd0d9a244)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee15c1b817)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x131832)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e80c)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x5702e)) (.fork (leaf 0x14624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf95eb25a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc31833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdf5b724c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x13e2644b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110619268)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf15db256)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141852))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd85a9248)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x1a228448889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x120810)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12222408809)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xff5f725e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe45c124e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xc217c2781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xb4d62234)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeddd4254)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd4da2246)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x15a29416825)) (.fork (leaf 0x11718f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1328b4)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1141df)) (.fork (leaf 0xf21a433849) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11f80e)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfc5f13e0)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12781e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13583a)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe619c31843) (leaf 0x126645274))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xbdd742e6)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x20238460881)) (.fork (leaf 0x1021f43a86d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf55e3258)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61d439863) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xdc5b124a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa25449815) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10d613424)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x121892)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1025fd260)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe6dc638a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x117e2826c)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x760d419823) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e434859) (leaf 0x1478de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12a824)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239464869)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd2d9e33a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf616c1d81b)) (.fork (leaf 0x10d18f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04406)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f2fc)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x73066)) (.fork (leaf 0x15224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1121ef)) (.fork (leaf 0x1e61ec39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe05b924c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e440879)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11161b268)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe61ac33863) (leaf 0x125643274))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbbd702de)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023fc778bf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12c8a8)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61d439863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12589a)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10c611266)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xcad8e240)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1005f93f0)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe5dc4250)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba354668c5)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xbe16c2781f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb6d66234)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1a224447889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21a433829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc758723e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x11620c05803)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12f8ae)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144858))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe2dbe37a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c5b897)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2043e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3546689d)) (.fork (leaf 0xe61ac31823) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbfd782ee)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x87)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf75e725a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdd5b324a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10e615428)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xced96242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1035ff260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee19c2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13783e)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646a899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xeadce252)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd1d9c244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105603262)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc2d7e23c)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5d03a)) (.fork (leaf 0x18628c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12e8ac)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdfdb824c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf61cc35863)) (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110e1a268)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021842c821) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x720d419825) (leaf 0xb9d6c236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0xf61cc3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf25dd256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d632c5586b)) (.fork (leaf 0xee1d439863) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd95ab248)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x133836)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61bc3582b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc9d8c240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xffdf825e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x128820)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x139842))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xb5d64234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee5d53a8)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd5da4246)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c17827)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10960b264)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1181df)) (.fork (leaf 0x1d21e434867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc658523e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfcdf23e2)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685286))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xe25bd24e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422644a889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11361f26a)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1c61cc33863) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x11d88a)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x85)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d82a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61dc39863) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10de14426)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xcdd94242)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xde13c1780f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x102dfe260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11862926c)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xc217c2d84f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11a804)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xecdd2254)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xde1ac2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x123896)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x11318f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x106e06262)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xe21a433829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc4581300)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfbdf025c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x114a27)) (.fork (leaf 0x1e61cc31833) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x111e1c268)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 21 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd619c31823) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720d412815) (leaf 0xbcd722e2)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc70881)) (.fork (leaf 0x1021f43d86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf45e1258)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdbdb024a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x10ce12422)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xcbd9031e)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1308b0)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe65c5388)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11762726c)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xbe15c2781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb7d68236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021c437851) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x124898)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16224446889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61b435863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc7d8830e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14620c11803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfedf625e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe35bf37c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x4f01e)) (.fork (leaf 0x14622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12689c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc2d853)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1348b8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xda1ac2682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x122814)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c0f817)) (.fork (leaf 0x10f18d) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x103e00260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1298a2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a62d26e)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1742d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b875) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea5cd252)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd159b244)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4207c0e81b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1318b2)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11e88c)) (leaf 0x340380600a113826048020))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5b036)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdf5b736c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110619430)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1be17c2781f) (leaf 0x13a844))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb956b236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xf61cc3585b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf1ddc256)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd8daa248)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a22c448889) (leaf 0x154878))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x120890)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xff5f73ec)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe45c1380)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xb5563234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141f7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148860))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee5d5254)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac658ab)) (.fork (leaf 0xde19c2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd55a3246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x108e0a264)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x116a2b)) (.fork (leaf 0xf21a433829) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfcdf225c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12789e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1422644b889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1358ba)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe619c31823) (leaf 0x126e46274))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x11d80a)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x5)) (.fork (leaf 0x1021f43a85d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf5de4258)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xde19c27847)) (.fork (leaf 0x16a2744c895) (leaf 0x185703604))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10de14266)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcd593242)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe75c7250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x117e2844e)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 8 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xc217c2d857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x760d419813) (leaf 0xb355f2bc)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12a8a4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239454869)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x123816)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1422741081d)) (.fork (leaf 0x11018f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x106605262)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc3d802fe)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1131ef)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82502))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b9370)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0xd619c31843) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbc5712e0)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x104a07) (leaf 0x14a864))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf3de0258)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdb5af24a)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10ce12266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xcb58f240)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2b44888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x130830)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14585a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da394668c5)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x116e2626c)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11b806)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x124818)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14224446889) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x109e0c416)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc758730c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x12620c09803)) (.fork (leaf 0x1962ac45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe35bf24e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394568a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11462126a)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3546685d)) (.fork (leaf 0xde1a433863) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc05792f0)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4e01c)) (.fork (leaf 0x12622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf7de825a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12681c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1aa2744a815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x134838)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43582d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcf597242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e18d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff3fc)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14685c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1378be)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235464859)) (.fork (leaf 0xc21742681d) (leaf 0x138840))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb255d2b8)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14785e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeb5cf252)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0xe21bc3384f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd259d338)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x151872))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105e04262)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc357f23c)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x6604c)) (.fork (leaf 0x13224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfadee25c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1101ef)) (.fork (leaf 0x1e61ec39853) (leaf 0x1438d6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdfdb836e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110e1a432)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10218428821) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc778df)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12c828)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xd9dac248)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1338b6)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xca58d240)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xffdf83ee)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1288a0)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xb6565234)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd5da4346)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee19c1b827)) (.fork (leaf 0x16224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10960b414)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d21a433849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc6d8623e)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12f82e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe2dbe24e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c4f897)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe61ac31843) (leaf 0x13b846))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbf57723a)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12d8aa)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdcdb2362)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10e615266)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xce595242)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe3fa)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x118e2a26c)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xc217c2b84f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4561234)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xfa1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xed5d3254)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd45a1246)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x11518f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d21c434867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4d82302)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf03de)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1161ef)) (.fork (leaf 0x1e61cc29833) (leaf 0x145683504))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba372)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x111e1c436)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1c61ac33863) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xbd5732e4)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c470881)) (.fork (leaf 0x1021f43d83d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc31853) (leaf 0x13f677282))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10d613266)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x121812)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744680d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x101dfc260)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xe6dc6250)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11762744c)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 23 3 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1be17c2b84f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf0dda256)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021c434851) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd7da8248)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1a224446889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10a60d418)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc8589310)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x18620c21803)) (.fork (leaf 0x15a2444688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfedf63ea)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe3dc037e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac568ab)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc157b2f4)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5602c)) (.fork (leaf 0x18622c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf8dea25a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc31853) (leaf 0x14267d284))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdedb624c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x115195) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10fe18268)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e003fe)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe95cb252)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc728e3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12463ff8490894720bc4138956893f0e9c1d48296893b09dc3f1849190020a72247c60112750c96192829688ef250c27a8099049110ee08f81210535109e4a184f7013a0922212c7b50f720a62211c4d108170e941d1829684ef1f7c13b87e28807106421183fd8f66207a1fdc381070e0a6a1f7cdc51ba90c1e1838c2087d70c1c60f43d9860e30721e8c30718350ef61838c1885930b2459943bb85922cc21d8c2c9165d0ebe1648b2c875b0b2459542d785ae2c921d5c2d716450e6616b8b20872f0b5c58f438b85ae2c7216ec2dd160d0dc616e8b0486db0b74581436b85ba2c021b4c2dd15fd0d560058af685d30ba4552435385d22a8a1a7c2e915410d2e1748a9e85b30b6454242e185c229d21a3c2e114e50b8e1718a66859f0b8c53242cb94ae0b2c1678a4886870b2c522434192721dba19fc9350cd10cf649c8586867724e42c14323926a15e218cc9350aed05ce49b817282b324cc0ac4317927a027c20e8110862b0e7c14b431389120c461818372861f02ec14b430d854216bc3e085a68617045449e4309986e0c1461c4307982a000460b42eb83ae2502172c05f12810b7e53e85bb14fd028e2e880a312850b7657d82a315f90b5e58c8b1b02e325040b88948859b2c244c88b0a85932c9c1538b28858f2b9c5728abb13162af2005caa900160b9c1748ae1058e2a545528ab500160ba416c8ae1058e2b8c5648acb15762af45588aa305d62a4a163cad315a22a2c4bf8a8c80170c1c18482e9154e0b9c54c82e515120b8453d82df05920b3416b82dd058e002c6e98dd11415002e0058a18858f0b1c51342dd85ba28c216bc2d7147d0b361668a4e85930b2452f42df85be29b2184caa915710c1e17482e705b22b345678abb157a2aa455a8aa5152e0bae5428a7d12f229fa165c2cb14660a7c51a42cb859628da174ca9b054a2a72173c2d905ca2a1a16cc2e705d20b6416782cb14b2296c5298a471492290c51b818514690ba61718a6885cf0b8453b42e585ca0b8c16f8a6a85cb0b8453c42e394c2000c53142e194de0a8453842df85920b6452e42c9859a0b2452642cd85ae0b3451e42d785ba0b5c51742dd85ba0b7c6e88dcf14110b7e0058a1685bb0b1c51242d985920b3c52542c9859a0b2451d42cd85ae0b3451642d785ae0b646e78dcd140d0b660058a1485af0b1c51142cf85920b2c51c42c9859a0b2451542cd859a0b3c6e68dcb14090b3e0058a12859b0b1c51042cb859228a416582cd1b92371c50042cd8016283a165c2c714390b2616482cb1b96372450142cb80162842164ca1f058f24dc50d400b92662832004c009139a002a162c0091396002a15fc0091392002a155c009138e002a154c0091382002a003c009135e002a002c00512ce001a153c00512ca001a152c00512c6001a001c00512c2001a000c00112be000a151c00112ba000a150c00112b6000a14fc00112b2000a14ec939126a254a14dc9371266254214cc9351272253a14bc933126e253214ac92b00150a4e493800a85232494005428f9246002a146c91500150a2e46b800a85132354005428791a6002a142c8d100150a0e42c800a8503215c005427f8f06001a13ec781000d09ee3bf800684f31df400342778ef6001a13ac779000d08c63bb800684571dd400342238eb2000a110c7570005086e3aa800284331d4c00142178ea2000a10ac685000d083e3418006841b1a04003420b8cfe001a104c67d000d07fe33c800683fb194c00141fb8c9a000a0fcc64b000507d6324800283e3191c00141d18bba001a0e7c5d9000d071e2ea8006838b174c00341c38b4a000a0d7c5a3000d06b62cf80068353167400341a78b36001a0d2c599000d06862cb8006833b1654003419b8b26001a0cbc55b0005063e2ac80028313155c00141878aaa000a0c2c5530005060e003855100090606003854f000905fe003854d000905f6003854b000905ee0038549000905e60038547000905de00185450001057e00185430001052e001854100010526001853f0001051e001853d00010516001853b0001050e29b8008828314b4004413f893e002209ec49d001104d6213800882670c64002411d862e001208dc3150009043e1898004821b0c44002410b861e0012084c30d0009041e1858004820b0c2400240eb860e0012074c2e90001039e172800081cb0b8c00040e385c20002070c2df0001037e16e800081bb062400240db830e001206cc185000903560c1800481a3060400240cf82fa0012065c17b0009031e0bc80048187052c00040bb8292000205cc147000102de0a18000816b04fc00040b3827a0002058c0bb000902be05c8004815b02dc00240ab816a0012054c0b30009029e0588004814b02bc0024091815a001203fc0ab000901f6054800480f701fc000407980fa000203bc07b000101ce03c800080e301dc000406f80e60012036c071000901ae037800480d301b4002406780d60012032c0690009018e033800480630194002402f80620002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x251a376c8eb12951b9e472894a8dbf1c6c4a246c591da252a360c8e912951af6473894a8227044c49e4111822224f2269c4d312951886310893c8c4b0a842d346238c4a24f230ec61d1279187e311893c8ae7187c49e45398e2e25121b6c713128900260048538869f112c2288954809b22fc27188768097013402589470ae624fa171c36d069e2bbc5788ae715ca0b1c35e834f15de0b1c5728ae715e218c45698ad715822aa417146bd9276049c5688ad715822aa4171434f869e1af4360834f15520b8c5618aab0696180416f8347059e190c1a18a4112da290a360c34f157a2b0455482e28d7b2aec5608aa905c51aee5f485a517cd15664a2872d0ab106de0db893e8d730cbc19a82968d5f252427c894902de0b72355c0d701a60a5a353c941034605a417546a5903227bc40f46a39282058c0f281e0822f045c49e46a1900a20244ab469f86e60ddc17b869d80da0a6a321c64314a918b63168d988d3718b46cb434f869e2b7216fc2df150118063008a8e8d33250c04f82d104911a463b4883b0fbd1a3e3ce89468d1322cc45a8520880b100420289470ed21f9a1c4cc8b07123232342cbbb0e0e2ef2341ccd91006336a210c2d508421a0630d81128cff212449e4219903608643ef467d928e0d64085835a8cf71e4c198881a8cf32fec16a8bf88ceb2f245e58bbb177a2ebc4d68ba68ce71bd44a1435d86ba251a337c93b01e6260c078466d8606111a334c16f0889199e4a3865b86c225ac1ae40b5816a02cc17541df83be250232cc2d50e82250449e849300be0baa32bc16b1281194e18e84190ba519463db87bb096b12d44a5464f927603ec4b580f68c9b250c12b82508c9712340c984728c9315943cd46478d121a4414c42d5928a191c16a89408c8f1d1c49e46458b9e187201dc03b129515760ab8574888324fc0ab82b3036d0d56349869505310b9e220894885bb124c2e142d9853e15720abc1570cce24fa16bc7c10f7a0a62166cc8b072a3232164c81d13ea2062005c2cd0c8a0b2416b82e1162e0b740058aa905b22ac41aa82c71589002e1aa82c705ce2b2456f800b15f119163098b40859b2d545a9864516860b345a2464585c22c4c1d583bb06e3184c59f42e186e219141a78adf05c20b9c565464595ea0d3c56d8ad115a62bcc573898d15c90d3e1708ac715520b8e1658aac85c30b2c16c8ab285970d3c322864705c20b8c32182ca8c8f0b7c54146458c022a42321c94114a601845284641980e001c604463f988a0014623463d98a61e4c62a463b9a0e107c684462f8c5e35ac4608d688c5f251c3178d69118635aa317c93f1ad212146b5462d9b2a138c6c943539b6a0b146db42e99b7a00246df42e785b22adc174860105ce2a5216cc3530c5a0b7c16c462d8c022a4a16fca7d05be24ec0458a7e8c272cd44a28697166d183e12d82410c130224418893a849309244a1460782ca07940ef4273977609cc5de46019516028454645ff95ca2b9c320863f053917f64a3878b106a158c3cd45f585fa0cbc17645f1825a0a6a2f4c27d0539179e3e385ad0b4d177e42987728bbb35342278d4e84c721ec4f6887c84c3250c1288249012e0a6c131826112a9176e4a184f9073617664a1857b0baf025c14d439b9286059c2c1431587360c52129c2531285175603e8091047d135e26b894a8ba70fec14d80550a1917461df81070789170e181843c8b83217c43082988b7f1abc49f45bd8d1e2512271c8f909c6252a0e2c93d0c3e07142d8c62b053916a61008203052d169639882b7127d168e23a847912a916862ff893a8b3f24fc0c9893f02aa07940de459d81ee03f43968049127d166e2fb82bb01ed166610180808b2f10e421b82968b2b107c1be45938f521ec414e458f8ed220b43df88f50fbd16263f189ed0fc9071649e861f038a18722c3c94901960374221458587f60d6a2c1c25904a115ee124824f019615e612d829a8aef201c405829c8aeb08fc4bb82428abf111c4ca84408ab71af435c895683af250429b848d0a520dcc0eb8105018e0a6a289c7d30a2515664a286870dc61c522abc785053115563e885548437251c10d85558f0a206a2a9c9450e821b6c38c45518e5a1c522a7c99303b915365b88b868a972eec12f8bbc8233046449e4549838607e414c421b928e086c110879a8a43241c2904547928207844ca81da8a8b124c1bc45438cba195208acd7d055635fa051c93d12f60452050c0a1014624f22a0ccaf19850aa668982a91a2914ce6cf85328a7f10a4268453d8dfa250a29dc719128914de2468376857f0afc6d44533857e369a0fdc7890f3500ee26d89a509a100e611181fa806f251c13c827d0f3100d601a893b0072251c41a8037127e00ec45d853300721da44a345338f121e6a105c93f0d5e082c35645318d1a22b2297c48d06f114b610284d68a53250424681da857f368c15f8da48a4f187449e45258dca1b8c14c45219212255a28fc6e10dbe0a6228ec93b0e5a17e20f0c1e11281145e4a186fd13ce1bda0e8c1d1053907ee0fd82988a2b1da447a88768a271f4414c450d86f626cc1bb450b8db6252a284c2bf0a19141e26a894a86370c8418d82968a0b25040b7848b05d50c9619583248a0705bc21e450191f6239a0edc1db128113ae2fe893a897710a425ac4f509a112be421884712ad) (ReplayFast.packedGroup 6 0x6d44cc81b690b707940f4829a8abf157c4a44599813a021c2cc4859856e154a42bc93f0566054c0db4853929623d442e86bc867300fc0d586fc866f0cdc19c8296909f218c4328298909b1e4440c4847906620b44188947127611f4024835a908733946668cb319750e6641687de86971d6c3cc8bc70ee60c1c5ed834b0c7a1e7c5d9839918da1dd43d28bc90c82325c3c0854117be32ac65e836b075e31bc6418c99195a32fc3d78cd30faa338c3ed8cf30fe60f643bc8d27057e34cc1d58d4505d23554299863b0ef520f66968d3e87a3348c67f83d0907733746764837996e333a415ccb719911e066488ca68eef0c2463d477598ce31ea320cc6719010e6632083988c7b190431e477397822f5a3b8cbc117b91dbe3a58baa8eb72e545d54757972a2ec2309c613170d0da61b48b628eab2d245b1475386d22d723a8cb4916b90ef61de877719950ef61cb877519710e5e1a3877319510d1e1a3876f19250d1e184875b18f90c261848347072e0ef46154309861231a21a3c751068e1d5c5f747518e9e1d545ec474f8e9a1d4c5e1474d8e961d445d6474b8e961d3c5cb474b8c261d2c5c44613875a184c5b943ad86d20eb45af436987160da45a54033801e003414f805b063600ca33bc41f109d16463a685908c5f2334465458d919a1632316c9110ee1162e48886768a57247444743ef923a162a0bac52b02e90b2e165878085bf0b2c56b82df0c5e2bb21c5c2cb07160fbc56c4115822a18b23bec1150ef91de63bc877c901f352c6ad48099a92356a402cd4b1ab11fce6a48d588fcb34a469c47db9a5234da3eaccf707d51ed666b8ce88f63335467447af99ae339a3d5ccd519cd1ea66578cc48f4f32c466247a5990e32723d1cc8919391e866448c9e8f3f0ec463947598eb231d2183cbe3060d1e765f283068f372ee45e64799976e2f323cbcbb9179d1e565c78ba08017002c5bf478380162df23c0cad707150b2e3c082cb155d1e065558ac285d336b417443bb9b560ba21d5cdad1b610dc66d58db085c30b845b3434385c22d92005c2e100162da2171c34316990b863c0837107760eac17182e116291e061a18b508eff0d0c5a742e99b5e0ba215fcda1057d18b66c8862c8efb363c316469b9b1a1a6a3bdcd8b0d3504566b381148ef3359408a46439ac6190a31dcd610c8518066af860087d734141f543d99a060f62154cd01055218ec68642a9855234623bbccb50eeb32943b9cc8f0edf31e43adc30918c90ec661983b08eb330d41d843af98620eba1cccc2f073118fe61683988c7b30a41cb4309877a18f431f8c27061230ea31fc63f189118f631e8c56860f2fdc183436b97ea0daa1a5cbf3069519e65f8834a8c832fb41a343bd8eae0ef43208beb0cf22ff2320c64118151d5e5ea8755977e1d4e5d4875197261d3e5c2874b96de184e5ad83ad86d22d1a1c5caeb05bd0da63178613075a0e2c5868ae906d1184e3098b388c5f2b541f7caab157d0b3e52182ce86a7290416742e987de0ba41a98dba85d30ba46e143ef87de18bc1a98db88c5f0ba46e04115822a35ec3178d70822b04546c246438c8635e43178d6e8c8704546c146018c0235dc3178d6c8c0304546c043eb87d618ec68843eb855234721ecc3d90c76343a1ecc2a91a350f461e8863b1a150f461548d1687630ec41e8830918850f4631f8c50876318f462f43af875e0ec41848c40876318fc62743af8c7a31721ccc399075e0c2461f43af8c7e31321ccc63d18b50e5e1cb8399061230f21ccc63f18950e5e31e8c58860f0c1c1cb867918090e5e3208c1286d70fac1b5867918050dae3208c1086970f641a5867918010d2e3208c0e868f0f441a3867917fd0d1e3208c0c86870d0c1d882e316220e621a1c61316790b7e16f83af072e0dac58742df8c262cea167c34b0c020b7c1a382cf0686190a2b7c56f009624ea217c42f12911d2667e883319f515ee2bd89428847252c2798422829b0a8c0d18169029902061508087010119b64a484f30cd9125624a88ac8beb00042fa47478e2625122f3c2a10bcd150e15185428e7f0a8404e80808b330a842cc45839286058c2c145a78542169a39bc949121624342818942897712ec4a54735878a26d41e3471b8d9a0c322fdc0ab00fa0f0a26cc07f015e0f0a247c3c912fa0f0a0ddc93b0bf6274c24741b9927e06e44c781ba89ab252c26c89bd09a9028e05181188e2f1c5c4a240bd854a02f238cc4d912951346268894a89b7136c4a5443d887a252237dc6fb128514d6000875a858b0b1429a40f781ee24ea2fcc5f912751c562fd893a8e231c644a247098e2a25122f0c2a50bc105ce0b8817285db000417647078f42251a382c2a302991bfe150808081e303c449d40fb81f624ea079c0f3127503d607a893a81f303e449d435986b2251a37ec29f006507760ee894086af0d5c4a344a1887e2522223c4471291111622289488887110c4a4418b854e062a155c2ab094107660ec8940837f06fc49f46f9837224fa03ac00300e906d60da893e8ce306ec49f41bd837a24fa32ac171127219c216dc2a30ca909361268942849f093c4a1424b8496250a003c00705b50946128894286c30d844a3435f86be251a1adc35b128d1ac6358893e8d671acc49f46f78f32251a356c6ad127d1bd63cd89468de70b1449046f18f3e))) (q (ReplayFast.packedGroup 6 0x107404f83be8b6318a42d84573927a15cc4ea861e81a308f40688240948f048c092895493db04cc14d49af927e199445c86ac934b0b1c1c589cb15a1268e419841f07ba208a4a9c94102ca07940ee4951854e0a723f0c9af0fc11d264a989ec86a70d4c3a489a3193632b464a895085c7254c5ac8941127e2d140f682e316c22dd23eac95313491dfe3a487d487a3268c3a483d08c030d4c30042a98e920aa231ec9530efd0c264ac863c859f254c4ac82cf0612320231fc9590c7d1d3e4a982cf0e9e2f721d7c959075d1e7e4ac879e8687254c1a14a4592a60b8a1b4c2cf12a60da2170c95305c11dde167895312b21dda1cbc95312b20b3c1cb476f92a60b3c3b7474d92a60b3c3a643bd859e25644a983bc868f0b3c4a98959068e329a3a9c2cf12a61d4a521c2cf12a61d3c5eb461392a60b3c30943ad92a60b3c1d6438b92a60b3c1c542c792a60b3c163434b934625641a9874906951d2e4a982cf0e962ec23cac00b0f291de61a98778822b0d4c08a477d86a61df2321c3530c8518ee1a9863a8fcb268c3f247db93461f6a1ecc74907b10fae3a48cf907d529064d18d24947f268c693484190821bca51ec16d0e0928ee18083be9473252451bc16f04a128d62a58bc8916722cc45a89569467107c4248a3186060efa4b4c93d083a045c185809b00b60a5a07cc0f912d203da4f4c7e113d21f8a517c7c50f8e0a62516c8a30e1128ae49d8401007e03ca4d9c83113650f5e5dd827117790f3e1e783d712a928a64a38387008a0d7a513c94b0db6242c3734a258db6250a296c94b09ee14b2511cae70c622b92125c94309f205bc12549dd928a1b6c4a285530e8227743894a219aae34f46a04a1f9a9a22246a74a1d859e254c5ac8612904320cc200882094370e0c1c2895494330fec17c837c8b771dac2dd87de942f022c3ef4a158f16284e416881a9423022412d8244941f31dc64c8c9b141b0e2463f8c6118d5282e64a8c97071231843ba4a09857e1dec29989ee940f11644a44a05883e0dca501c48d09361e24500c8b7115d27de0a9824493e723d43c1c76110ed002e4a9878313e62d5c4f889ed001527ce1a1800a93e307b45a149a39a3e21ac69049539612055c58543539292254c4a042cf93460b3c2b78352934724fc4f882cf134624ec2b8835293e3251c1a9804f059d27be6d982e893db0b8c17049e38b9218924efc48908e5274e4a483031117122421e405190161f7201ac051006a1bf216ec2dd129122264458889053915161818544939b107c42483c8892f125c24588ae93972b9c0938ae493930c0c20983c8938f016c4df49c190ba23ba4dfc03d0df926d648584fb079126ce2dc87de935f274c3f3468f891611ca2d3c5c90b4d09d634782750de918d602086fc8a4f24f42e785268c6718d4319895692a332ac6608cd112a126ae1c6829a811f13d426e4083811e020a4d4cb6b03ee2db24d3cbbb0e162ef216fcb7705972d643a842c785960b1c16f49a596b20d0c4a08b7916f607b45b08b4305c5268e1a9804b059d267664a899b98d631fa35bcb6b0d6e2db2033c0f701e61364033829a932335344458d4e83db2dac0f68b6c931b33641ed8cda931713e418183bf137e0f2a4c4c94905ce26cc22249879a5e35024c2c0a10ce525fe27d84f30d8125f65c88b9892f3219c3ae470d97761c345de457799b215dc66d4977917622a24b6c7e7039e1f7a4b5c85d0ed222dc106475d8eba14d24b3c333065a0a5a4b2c05303b113f627e894892c7000414b496190ba22dc331851492a31ed442187d519e61f6c1ec895092bf16bc14c495d95ce2b9409bc131026e0a6a4adccd119c5020e04186fe92b3308c3b58c249187017446141a98d5a06a435949518fe6349c4a88d331a8a35524a9cd73092e35d24a8c7790c760afc3bd83710a660eea2dfc703053915ae5cc8bae841b21dc106887e835f15ac34781af0b7d1bee10a82090df5253e31189d70ae525364a388b7126f1da40d6c6f5035a1c1a49ac9470ada22fc37a49338b961892026c7690cca0132498c94309f205bc34c45b3927618a42d984ea8d23241434840cd8192033414b492f928e11f40248358925b09344c9824e92570324066886c9253198c4458874924f13cc27d86e6924b0a344ab4923927e19f442d86f88277252c27b803a827304ec09c8954924323d44a584e3040a135a48fc36d13ba1c4248ec56305b1246e2d287109233250c12c816304a5245e050809f0c39245620a80c507f11a1e3458687053124462b282d890d721ac4a58435886a2522486c2d50142187247fc85d007623f6279894891f3054c478c16b0e09166649d80c9111d0e7e1cf80c90b3123b60a988eb831a1c12474c94304b6025c12648e78b5e2414472c7690731237649d85b50c5213aa46cc93b106216d4314872d09d51d9643f887d0eca198c14e427990fa09e443b475f8ebe14d246bc72511ab1a3438e48d3852e16a40a6442f885e10a447b86bc91a316ec49d48cd85aa1c422a7c93f03d2011c0dc4253928609444c0825283b725042a781da91970c9c0668338918f0b041698954918700f406681910df922c618082ec91371d044a14891843e087414b488f92760acc04380f290f70b541b648738e7a1c7c3884871832a0db215ec2bd0e2121be0b4870490db10cc218829690d3) (q (ReplayFast.packedGroup 6 0xe241a5459b959a0b222adcacd103514763c8878f1571108620f8a1b06ee017c4a044119a9a353c50f88870ab50ede66f8143948233bc15440e38d762f441eb8b91098a2e040d88b430faa2e345ce84ab096e2b2c0598945045a1cc40ad8ba517662f245ef836b075e2aa4480872d157a0e2c522875505be2e2c5cc8baf178a2f6c33c863f18e2250c3a08ad3143a1d6c3b9830918da32144de8159015205cc3e18ab7048202444a0851d106619bc41d864119361e543cd83070eb21e846518cad0f4e0b54133826f1276336469581571b3633ac2638d8900be044c2108143076e104416486a50f56251c659877f071232fc3ed8c9519a232ac6718cbb19e633341ec8cdf147e33bc69982a9148217546ae850f091a168c44a8abf016a038c2cd451d903e017c210422d928a008400c85390e120b544f2857b0126250a0d8c4c5096e02a45658173016625142558153131e06c4053815b128609040488175137a1f0c49d866f01f620cc542881b103e000420f8791155905d63968aae82e72514116808900fa2b0449d415b928a008400c85790126090412780890e5a24ea059cacb128a02a40108019137a12dc25584c5127a02cc4c781b102b61f0c0538159128a1d0429c872d1276022412080f1012220cc40f841f10920f04181894882b7250c2bc860f0482022c044807d139e24ec28e85e5049d02ce26284ab096e2b2c0ac89bd098a12ac25b87c3159602a449e80b3127a25143e18ab50e8214e41b6872d12760224510824101222b3440c841f10920f0418189488167250c01080190af22514059881f0c1e169429c82d5128209440b7894882b302ac51040b39286055c010801f0032107c42485d911d2025c059899307820564181815b02ea05ca566c7910f1e2ae2555c3d9147e34cc2ea8a4105522aac677492d804200644964acb8d1a2512496c9430af2024c4964ac99106353a563c31f153219ea094c1290c6224f2562c92d12852b0e05580b10481029e05380ad04812b06396824e939f24ec27589cf0b412ab64a28ab9123e0b545564abf928e1e4c50d836095731b6436b82988b3715bc01f86ad052e01ec2cd4a21928a02c40528a20956f2514056807f144309042d2824e841f083c14e46bb8d762512480c021003e2b9c572895d025224ec511893c8bab34ac6978d47101e1de415f89ef0a661dec510863a832f1d0449e40a9832e24fc25584c50baa008400c84b7015215e4121857512761ce44a2868d049d02a60cb893f01521a344a240a99286131425589010152090c55a4901898a250c255823d15691bce48086f2956b25142d28aaf8a7227943844aab99be32cc41b45358b820e4e3b0853487230e441c98954907720b463143d190760f421dbc3b7198d29ae49e841d00be04620cbc4c5095626f40cb87c30d4a251c555881e923725143c7879115660a6436b8708832f131425585d5096e26f420f87c3032e029c0548243056e246c55a8943125a250248dc609103602a412182b70baa093c5598944832f131425589bd047a0acc11f80ad04b6250c15b893b128a107c2ea88311036065c11f825b128608f4159893b128a17542d686d90c4a278c535841f047a08fc48d80ad05aa18440894197955e279436b8539032e1e3c14c4ab5928a1b645574ab38f1e0d52127c9450a721c2416a89e5049d2ac63c285578f16155a557c9450e220b54556c741128224f402f8112955720cc4188609152a02b411f47199296134c4dd8718954f20c441241bd927e06fc4b781bc954b1f2414c878f10312a8e2d586c70cad03e607c893a9543199445c8876953f046c14d4a9d92862e943428a9b975e2f124d2c93b157a2692303c60712812a664168946936723ec4d94a9791ee21fa2bcc2590af12a5649d8049056603c2222c43d02121112549c66110ed2a464a584f5040a13523e4c7c90f9a0a6232cc78f0f92206a32bc7cd0b9a18921a7c6570cb104960918125069e10ea33acbcb0cea2e945d74a8f863e0c4a2aac82d0f7e28542aa8298951b1f2c42486a493630de44d8837694271efc50949a7934e1c3414e4a8b88aa2552544c7bf150f20c440d406980d201b40784a85817e030414b4a8399c635546798d4507b22a0651f8d32891f0c0c2474a7f927e06645344a7d8e5222f437948f18972130c26488f10166274a478c8f1129129ee2aa881b0f16149253cc5b5053929de4a4848b087929d622b894891e323c44a0439981160e624c1c1111306044a478c1a311e129ce0ab887494e31b6c537c90b11dd29b61e289b1078529ae52c894094cb05240a28a65128919ce3a0867291a3017c29b45299282015c246837700de14a202ac0550145022e04588d094d324fc23e8a6094cf2224001829a94cb1c94343870893b721e44ed887e94c7000c1ea829a94c301240db4585928e0c7c2c24a5f82d610f252ec76111ea1f9a32dc10d0236196a52dc8f711dd1d7e431875e92f7250c128897b0499296602f893c94af25040ee897103bd1e1641a881a8ebf1e143af476d8eda10f252ac819109a1e3c2924a53857608f2022c7310e5a03c4022893a94a3251416a82d1144a247a527c2d105d5078638882d503c11cae392872b0df129360a8815d82ba1c12525c30b00fe044213dc947009212041ac41ad8e0e06b413d829c949303cc05380f493ab) (ReplayFast.packedGroup 6 0x2a5449f4b098c7e2f145ed4b0781b20a6a582c0ad053518fe555863e86132aac184436b95560daa3cecaab0f390c1e55583068eef2aac3bb434795560d1a581c835104925464a8829a956f230455b894685e70bcc1764b0181ae016437e4aff92920c0c33680cf08792bf620f89cd014a2a7a537c7cb14dd2bee03b807904912be60b7844895ef01dc03d83be95eb212416440a5879202941df4af389e613ec376450192961efc28042db90c20b6a578c213074a026c04049ef9976334c3da80a90fe61de415f89ef0a661dec31d8d551a8a2a04255897d99c6210c3ecc683198d1f5e5e486750d0a25f20e7c1cf0fb21f5c0d64aef94ea281c14d4aed906610043df881a8d7f2dac35f8b6c95d7152c5e24a67940e299a107c1a9041e1aca162c4e1058911fe23f8ae99182251a166cc8b191a0b344d54ae38e421cbc4ab4ae195ae157256fc833105a24ba56ec0050539299e53a8a6695b7022407e488b9292222c2448971819e111a24eca7909391ffe3ff89709117222c4a44ad990ca150a297c3fb0a5d29de4a4816f14ed2b5e12e825712a92b563c4882d103525ce4a1825902ce25ea36ac37d12e60de2369c6d30daa0a62567cc8b0b263232566c49300be0dca565c93b023e038a560c78914252afe4a484930a052ade24288b9127d2ab64a5885d12b12aae5f482b717cd0b861708b5916c118e665187c3194118de31b8639053926be100842d14790bd617a82ec8f4f24fc39289ae8a07252427a8502833f067c3d349eb90f227ac43e4a9180be10641b94a8b83d6079c4aa4a8790ba14944774a418b5a1892173c013001e252443684f502da0b9a05ec0a71586056405e406b806201ac0ec4a3f968a1cc449f8b7516ee07b45ab875094730b5c5434a218f862a1a4f2c7410c4123563a088d4938f0d543a0871c935b050c4bcccdf19c21a0c663882a92e31d9c3f04275945e14d20e3c1c704e925663df88fe924b1f2c4248818923f2eec1368bbc8a3f1e3c3c8851e91ff23d439c479b8e820db221ac94909e610d416e47978f361e5c5dd8bbd17662e9c4d68ba491f323dc43b4873905a1efc412483b8f2222a20e3c715038e17e2148c29112491f9627188f515211f6e0088017062a0bf420983be8e73252c35e89e70d890fae1f587388cf30fac3ed463f8cf218fa1a1c34316f10b861708b7a8e7328fc3f243b1947e34d2154c2a919ba33c21d7c3af12b20ec463a46d1875e31c224dc3af18dd0aa61548a4087b333d41ec42bb8936250215bc2b7127e0aec39c893a8a531b4434687250e11075e29481d68a6b057c29a480d90d623fa3eac413083e1b2216fc7b705bd13f6485894309fa28e23d3c0c1138d1dfe3c389788ebf21cc4a247598d9a16bc3124339831a23e2195c32b067119a64a484f50cd10d2e02c834a8cb7196c4a347558fa21d7a2eecd4d1a9e17745454749923e251221fc949020a047421f47318c7a1d52364c831103d08b6363822c8d771e443c782988caf1da445b86f48c3323ec360460f92161b02304c42b0bcb10b414b45a58d9e1af22cdc8f51295156e3b489050fd113162148948896f1da44a344ab99e60f62210c05d0df90ff642e88f50d8909d613a829c872f24fc2b089ae85b7197c16d42df91f61b24537422d8b5e195a0d8c41907f105ce41883fc82b715bc37a41178ed224d2059c93d022e25c408c40a98efe1f6a012c0251281016e1818948804b02a4059893f02a6102c4de87c30362206c3c980b3127e01740c8805b098a02cc4de893f01521f0c0d8881f0956263c5618159096e0094060815b127900964de81b115760094116405b8c6a1082012c3890d762f441eb8b91098a2e044de8901016624fc5a280a902a61f0c0d8881b0f26016c0f68b7517162e645ac8aa907161d442a68757178a2f6c33c863f18ee0b7c5c68b9d176a19d45ef836b075e31c46418a0f0f2a1e6c3ce87590f42328c65687a7004a064440f805d083e12ac4c78ac302b2029c0ab8ceb098e362425b878918c631ac63f8c95195605cc6ae8793127e12dc25585190a1e14dc22f88a1112a0e141c186f904c6079c4aa826f0a1211544a441739a56263466087af0efe1f6c20f890107ae1aec5c88d9b02b605cc49e8ad302260e5c1688ba4884326f40d8822d845a251a208c789128d016e5228aa916c21d545ab82c707162b4455d840b00b60d2e0608191137d0b7e5a28749148a24fc5bc8b7b03da2d5c5b0422d8f861e2440d41b1898a12ac05480b3127e263c05388330c1220c454a882d128d05ce695817280c301844a04173997a334c6718cf31555056e20f884907820c0c4a4415980fa024412040e39276022432740b3898a26f43e184b70956251456580b3045a1cc40ad894301c60db42ad8acb01c60db426284ab096e02cc4a2822d0e62056c4a189bd0b3606c45658945098a12dc059822d0e5a1cc40548173137a20cc337856f02ae22e43588281101a12ac0ac883b02b6250c071836d0db22e945c88b8116862aa44808abd071629143aa82df17162e645d7872f0faa2e345ce8cd917a234ac1eb82a50d761e543e18ca31b3633ac2638d89196620b44a3834b105a251c26284ab096e2b2c0598945045a1cc405481730482099c13785190a1e11bc23384208697357445488ab0b820a4c16c8d3d082218645698c77143a)))) (q (q (ReplayFast.packedGroup 6 0x18de0028636985f06fc0ab8876985b17fc3bb46918d2224f2615c2d102210106020835c80e701cc07947138e821c4a5eac1e717a90ec61d88d44867b018419e4c2997f21dca5d1cc63128e31dc1c48bcc8bf32e8c2fc4c2789ce141a608cb45127e25045ac81ed1821309663f8c12832f0db4062819698472d7c2a58bc4984317044574c1f905a1e2440d4b81929613cc5c0464d808606fa160c943058219325efcbdf06d530766a68aef1a9d0ffe36187270e210b1628883ff0589306e6018b7586aa2c6e55c874106d925ce2498940921b25cc4864a9f86aa17044564a3b89e60a5c2058a3a80df02940378a9e93fb2dd45bd48a7915627f445348ff862a2c6a31cc8e915dd17564a5885d11fd0f4653183d088b334ac6638cd10f6a02a465d8843199a12ac6958639150235346a789910baa116460cca63076d30161d28c04982f02541ed83c096330e9458c46c78b5e1b1a60ac02507f5304e64a8b7e862f0b4418b4c118ea21532607c21104260a5a606c2c1000d302e04880b114d9302602580490de9301e419896e8d8f1b1c4f14c0581360efa601c6d90b4d263e36d836c847f08fc4c78240980315345cd4bff812e2b125fecac50ba215e25fdc9a705352fe62a6875a92a3336466d898d12a12fde34d853297eb31b463f4951901625425f9cc7f199a2fc664a8b7f1975282e5058b7e971b23d45c64bdb8ed22c5a4d3c2f707020dea3d1c26d000a269a1a9ccc717661f5c5ef836b09362ebc5e287a319062f6c64c863f165231ac3d48c7f06a52d7e5cd8b5e97df18fc5cd8bdb16bf2e9454e8baf16bd175e1e483c505ee175a5f6cbdb0c7d021604286fe93db0f2405289ec97d70bf41df4be9928e011c1c3835c97cf2aec49d893d15a2288c3b746d392961b4c280496f92de251a5f2c2fd05d92f8e27384df09ad2f7605283fa858b0ad4162499d933a2dfa4b7c36112de0d7a5ecc76911ea25b25ebcd4d16ca353a4bcccbd199a32cc4bc4bd585621be2195c0950165016602c80c106552f4e161830a95532ae43a4498395520a5a019c03f00651a4604f898285730ae420482c4880b20b43c48824839f100445b89050d2210142d78b1d039d1e0614c85cb8b961d623bbc777068e1e045e7c38918c12f363ba8780979720044f44bc3930624f22d2c94b11f616925e0c9450d1a1b3c3844bbf923217625dcc6bb1511159e2b3862b037524561ce84011229235636d88d4976f24fc2b688bb04152ec62d881ba975b1da43ee45cd8db217325d5c9450d1a1c22510c39d14412ea610387089747069c275499d98ee251c6318389133917362e68a40974312442da8588972f15c45cac8390ed21bd25c9c5ad0b9618925c7ccd907aa336a382c2110e09282e63b8c6d18fe282a531ccd919b6263453185768b4f16b42d34b8d8ed21f7a5c5c7ff09392e262da8050935f054c4d74b87856e1cb45b4426d977609b45de49d793ae188a5c2c6bb17072124412470582a61c125c0c39d00752aae3bb87809553102c2fa477b8ef614ca51ac7b310921b224f7c2b70e1119d627c89488c7319d44f745d58cea17521a9c6390cea0d4a50eca35155228723c0c6390f010b3e51a8aa915560b3a3a7caa9146a1d3a3d4c6390f51150631c854086d32aa41b44777955228d43bb476f955228d43b7474d955228d43a643bd8c7228d45548aab07791d4e554875294872aa451a8a428c272aa451a8612875b2aa41d642c795520b1a2a6ca350a991d2e51a8aa90e951e5651a8794801728d40058b8f17450afe33a82be8a6719d42994b7f8c7232aa5beca3517192dee51a8b8a965318e465647019652251c3808360965320e42b885f8907f2a2c0034701907e2ca22dfc7010b7d2de6418881a8127024c0894b7380822c025b8c947080224ba1a3ca350c722aa463b8346941319d43be8a0896df152c5d24b69927e05540de8b6781b2090a44dc20511360db25b2caef054a2222486c94302ce250c12c839b121a09320fec76903fa0a6416b81c311c907f60fc81fd10ed2d8e4a5803b0422102a539c15710f227f45394b5f978e2e443ad4b5d854a164a5adc5f30de92d5e45c868d11512d5655b86f894c322dc4a38ab71172298449f4b5395de12825a8c94b0f7e214a5a7c4f914ed2d3632f88f884d309a44aa47718ee218fa5a5cab711512d264a588f70b492d1e20f884907812d064a3829b07f60bbc1af4b3f916e21744544b3d82662cee06e829a96731d0436188d6966f106c0044b3590ba2802599c0db01aa06fa0b0c7691625053e0b0814f0e092cc64a587bf0c31289627984f9144a252a33ac9491b3613ec6ce4271976a19d2136c27104da0a6a597c195128128d65c0820717051b764a18ba7176628d2103c9450dba081c4a1412b8256044a596c2fd052d2cae5408d448adf1dcc184404f8ade013c49f4b29809e17e24c0c3c713020f22593c2b314212c96554893d15a6272c1d649a5891a0c7c1b9438b95520e2c4d24aeb97362ebc5754b23905a2c8616b881a963f126c6414b1d8f0e1e3414c4b1b852e2c6604e83be962f22dc43f4b158d961b3414c426787f6099c50d438b87160b1c5118ad2962720b43f34b118e5a14e2587c2f708360df2586c5251289297e4a4886d0606297a4e7c15710ed16862d084eb139e013c15b81b692a30f5440389509617) (q (ReplayFast.packedGroup 6 0x13cc18188d515fe16542058afc949b03ac08585948c972e6454d8bec88f3102c01281a3149a0a6a213c47d0c950ae623c82b885971cc41658b768557143c28c8205091a109c04e81cb158a0f2c12b840f15ae168c15548cb8046232a0f7c1ef000d19163a0864481df03bc214894881df1a34077435d927a1f6c1ae49af929213cc46a47db81d6042c1bf40ef81de327c07787db127a294456089470f7e2b1c4d74c9f92761cb42ac87090dca2ee24d7c93d00be12344a484f3135d3276075810b0da926be4a4893d15fe10741818bc306fe25ae04a83fa8d23016414b4533927a107434843d9998e25e4421814307b214ca46cc6610bb1232e08685d68fb7277435789428cc3015c1c389b081df03bc214894881df03bc49d872d0ed61a3433088f510ba22e443f887702ae232c42e88f5127a03bc49d88310f7e1dac2468205029a1f6c4d78a71129219a427a892d14cd232e4a186db0e111f6e49e805f09ee0c5c04f87db0d551986077893b0e5a1dac24688d90ace1e7c4a188f510ba22e443f88890cd105fe0bf81830cc2083c43a442183460a5a077c0ef128e10041988523084203942658439019a104c1fc4421873a03bc4a384010a460cc43b581b1127a23d442e89dd117221dc4a1815701de251c20083310a4608140a68421019a037c55f442188260fe21a8c05d119503be19885230f7e03bc4a186db117e1a340cb88f5105a1e244b58351073a0e6620983f881df0cc429187bf0ed6081447a88bf07321abc43580e5099610e42588515019a055c332823d08260e7c1fc859701de06ac21043518ed60d4463d4c978af22b1264ac6cf0e4a1c22613c7270e110dae5e2836a96b720e45ad4237844a08bc2834227846e089c2834715858e0e2c5698aeb157918ae26f8c26877705ec33183ba8ad324ec2b4862b0e2903d6024840101e9324e4a0849312912c9649d8abd1649324664c87a897cf2aec49d893d15a22f9c5118c8f8ade1a1426a4c8d858e30423b7c4d50ede1a142b74c8b83ca06f225bc4b70de9245649f82b314d11d8e19389148083251c1908040893b1d8c24e4c2598ee0e2461247638ec61f825f9c94b109e256229ecc6b17e50ba62e2853c857f0afc1744c898f1222aa643c7270e39320604a811898fb172430e4bcb920a2f2a618c771186218fa1b1c04906c52f2e2db8bca98f725b40d687e698f3337c1ec4c7592f20f62639c153029906c606281b098e31b4464149d9808606e242ac9d90a7916462c88854935f16d440087e8833306644d74c378cbe21da5b8c4e311ea1c6205fc93d017e30da375c947064e2dc21ddc6c30b7e1baa1b8c37107750d4e63b838906a531be49c80590b2d2c6627b8b1898d316b43ef4c6791ea29ba632c4f316c6108a54eca9d17d9134e4e184d298bf0c740d84135826a2552114c2b3045219ba62ec2c70ea1316e64c8b7a98a70e746294c59893e12d241ecd311a82355c31d811506e220f41dd4c57809210040794ae595ce04e45724c558fca1f7a629c4f309a131464a48493128120f65fb86011aa634ac41e4c4198c22f824d6c837135930de04d811898472e445cc8757184530ce6698ce297c319045bf8c770ee913565c8874d0ade2dbc5214273843e09ca23bc849103d099e27284df09a909961338265143509ce4a182d108ed09a65dd8bbd04e609a2594cd4d14ce353a52fc90b13812356009800f14bd226e103889a84eb05240bb82748f3f1cb446a479d828a30da1d7c79d075d0c1e18383ae87570c1c3cf42bf857e0eaa1b8c2bf06e11ea659487a896fb2ca46604b7b965232fa1a1c34316f90b861708b7c86d72f841b54b7796ee2dea5f1c4fb12912bf64248afc8f371e6c4a24b5f9866251258dcb1b12890ffe1ff89448b3b0adc2ce47138e2625125a7cbe312952cf61ff89448acf159c49d4af1969e252252cc41f109229641bb49e593ca24f229ac1490a6925664ac894a95d731044a246c78f821b1a162c483058900ce0608032927302fc578477f8f8a1dfa1a0c30506810cee030833a8b03018449c8580867f055c19f477395d62d7a090c0b1167901d6021812103d2014c03a43098ee60c22627c143106e337a5e9c93d148e2f4c4aa4055927a048402a495d8426021c11e463795ce2b9431b895c8ce7055c62442f19286173c33942ed85e20bb21aec43b06150ca615b870881a70ca41ae408d81a60216046808496e706440c682969487290c18441b582aa06d21aec19116e504a61ae893a812724f40948092989b092404882508e031b9435d435d8e020d7261fcbc50ee12bae61f8aea8e9f055c11e463f8e9e18fa625ca4b07f5312645b876910ed311e27b8bbe93af212420245c78b8e17820e2c93d0b62275c0e24c458a9a1d5a3b9c76f0a961dca621c789109220925c2c831170914ce5408d2f1a8a35046aa8d510c7614ca610cc21114d0b8e1718b7a947f28fc5bd4b7f992e2dfa610c8b70d261a5458e8c2098831d041ff467190b619c261fcc3117890d8e2008362987b25045ac81ed068d01be03783c897bb0c0c5ee4c3b81620f0234dc78910ba2802299c1150c020afc34d83ab0a660ba261cc41d18092c4e3b18807162530de0a58a388e7b1cf43884c3586aa30ce361879a8eb317243ac475d8d260d5458e875c862f0c5c49e4c318d0a2e9a614cc290611) (ReplayFast.packedGroup 6 0x2d3c135c3b9076a269211ac41f128613dc102898303df102c04e8bfc83af0574357894282bb056c01a8351127a016463789391306068c108815d0a3224f420e8c6f00b2017c15c848d0cc223444d381ef03ae1b6c36184790c5505760d1893d083a017c246868d08e623441358ab50e9214e436d872d0e320d24044823502ba0fea0f7c385127a107402f8a1b148e0abc16181ef12d62f0a1a8c351085225221a8c2ab0e820d4429182c910aa1d2436b86ba88eb11d41c2866686a30d44214894886a329ac246815b06a227744114a6b85921a343c7879115721c4a210c413073a108215cc50f0571287e20f8419059123f6200849f036108be1c08387045d21563a08a1e88d70be41c0837e82b7251c0ad893b0f12045a0adc48d11fa2154235815a91fb24f402f841d12920c0c1b9485590aa252c357894313b90e3e2bc838f15ad21560ad848d10aa148c4e28ca690ab24f442a83031291075e3a482d503ad215602f841d06e51d560c986fb90b6078a2eac19f052d085610a88550df5056e0ad87550baa10a44a4475592961efc60f89468bab056c4a38c1f0f7e1f0c47e803a82b7251c45f882d0ed21924246841302b621ac2ea815b085225222eac94b12b223d43df89db0d7a1b14103852517c606ec3aa80571535056e2ea8947105a1da401a848d073a2f94535893d127226bc0ad45d592961efc35785d5128529ae1ce8413128e12344a4866d15fe0c0c2798a6b13da015c1b94a6b8f66275a50fc6d90e911ace04e8c9684cb1c9433286b2845f08bc132467f80be19fa49bcc471349219617b837c9047252c4a489af18c906be0d789468d4f0b44353434d93222e8450f434986920d34337478b8f260c7c54c88228c7324dc4a34117928e20e408b89468417250c55c82f081df24ec396820b01dd179617c829a841f083c43e40ef92761cb45d8403581de252c01a879306620c7c5098946806b123401a893d083a017c1b98303129110ee4a586cf0a0100d601a848d01de10ec435878b12961efc3b588f513b61af4362820717c619840ddc94312920c0c0b78639094100d6077894b006a1efc56a8946806b104c3c58943087621ac077894b0ed6123447a89db037610ec077878b006906ee49d872d0ace06ec4a484f9060605bc2508cb5140e2d9400c8780806b03944a1839f035621ac3b5894b11ea276c246894909f20c0c216816f0bca1f6c06684a1196a0a7c01a8947140e0a6c43288e9145e081c35e478b887621ac0778958837724ec4a3878b0ada06ea21dc6af087502f62bc80bd0535261627c830315f11f6e1cf8351052d10ee4a18cc319890d7649e841d00be1f6c21d835d14d60b544c24cc581de1752661c0ef0f7e252a660c72d0e39219645f865d10ca145265fc2d11285183e4a586db0c1d14160d5829700ba141265cc1f3053532d60878cb48e2f0b5438b4cb780ae0dda2f2c0e50bc9115645c885d10ed113e22a844f12a932d607584a09527107c20c881e8c33252c36786188f17251c2b6883911ea22fc4ed8a930dee09f42d84649928e1e2c32443fd87fa252a11dc0d504751c5e396871684d70b540ebc26b03ad1e0614d83fb00ae0dfa210c0cd08020fe2137c4250f0109ae04a8bc2835706ac210422f84de09ac14d415b928e0a5c3c488bb0356056c58040ef81de1f0c117831f128e20b433d422f845e24f420e805f091a0dcc1818948926b084419c40ef845e24f43b580ef0a4632d43c9831f128e22fc4168935127624e435c82a30a5e206a165c2cb13e227f257fc94909e62bfa65ac22f127a107402f848d06e60c0c4a44533927a017c168853283df09940f78a1a99631cec36f45918b2219da077c0ef08522522077c0ef007613cc4a44ac995923532040c213010132be04480fa995b1b5c35d4cab8a46271439682ab0d5e1b244a187bd0f821d043438538926b1e4c18f8934995310a45c0410b81d6042c1bc40bd811202f2117c22f0852252254dc30506e51bd643b85490fbd08be117852301de2e044a4422f845e10a44a4422f845e1bd465482d50e921b5c3b58a9b19560c7c1554cab845e1bd465487c105aa0b243a486d70d7532a66548429129132a635789429537251c45f852e94a320c407946f58dea10a44a446f58dea0c7c155822f0d5e250c16a82c90f221e3c55c874891a7252427989d28deb307c4a3422f845e10a44a4452f928e27d43e082d70aae1922117c52f13ea1ef43b5822f0f260c7c4a388bf0dea159435789430e822ae43a4422f8a5e08bc15582c90f821ef434387130dae1aea117c0ef0a5e329c3e18943027608bc65242ab883e1234528422f89be250c27b8205091a198454d8afd00ba043408780eb02160bbc155829711a605a41174ca7928e329c246841f14a1329e3c482c894a325245288312994b081427b8506994722e443b452f8a5e10a44a44b3789de2cda623c06100be18722d1c40f0b452a6e33089b102162bf2297cac70d1a14ba117c22f04a514be623852f05921c4c36b86d90d7514be6238a9b0d4a251c6518023004203ac2974ca3994612343304ca39286081457e4ca1928613d40b78248946f250c27a8a36993f1c9458a8708988f2a6c20f831312912a6e3468a9a95fb311c4a14a9b80be018424686af12861d04528861d0b920b2438986d70d7529464a4805d00ae))) (q (ReplayFast.packedGroup 6 0x26c2c2473b927a047c6404587929207940f4885b05f61d2a2c2c8f1052d157e4a2871f0e761c421e2c5530382250a1a2c2d500be015c49e829b0e82160a0e0c9410326123431540e1895a1324291850f0a3227143df83c50ed6037c07089ab05de23d42af81c10fbe022c4a0834508cb1efc40f848d0b290d16117823e838311f44188833105a211c49d8345056620bc0448585038205542328587048520be49d82b301a208fc54a80691609157e4d583c50ed61efc4d9893b0092251436788f508fa037c25c89c5111620bc4138a091282064c2af8a771106250c42e89c10a421c7c5578aa1112e110443b4a098f7e26cc49d804911ea11f4521488b878a26ac47a80e101be1dac29187bf098e12e44e287e7103e107c3f68949111612245044a43928a1b3c42e8a7308e2276c54b81b7112e0adc3844a0997ba16524d5c5231582251a353c2ad04850f1626383c4819f033c4f6469192721a421dac7bf076a252a2fac941091a017c3534573936e0dd221bc9470ed207ee4a388b703f504e609c8a470ae50f1621b85f4815702ac03e83c4935302bc03f83c4934f1aec59042cb8c7a25045ac8b6105951f5e5cc86dd176a1f5a275c93b0b7220c427541f383e62502488c91105311fa62dc88390fd126961818413159a026c4b34983882625ae18180a48ee727b442e8af28e9727b42af442d871618f45b089fd17361d2c3b9854c885710b421580cc92bf2f5449f430192920c042158af0926f3554496c63b141124664a587bf0d79239e45c88a891b324fc0f48043185d21be32f895e90cb1d34618432b927a047c1954823974e290a04cc93d013230aa19bc297066e2c023edc86b18911eae3e088e68ee3252c28986bc8de71b0c59c8871127d1a665b58b6d128226a465c468b9286058c34c463f8db61b9a31bc8350f96310a315c1e900ae076a0e0c15516ce07022d1c82f0de515361c5863d16c227f43a8854d18462e443a6863f16de1dc22aecb1d0a6a0a622aac91f0c6d14be279830318721ae20a8c151063e251c19887931426252c2978429129114be0a8831f128e0cc43c98a1312962b1c3e087bd0d0e1ecc164841f091a252435789af09e60c0c4a186b9180a24f43898769117e1b5c29741e3928e22fc25b4055929224f402f848d02de028c02a82d10cd213d4222811f1786078c14d43158826015c02e831513d9078e04c81ab03c5147620e83128773252c47a83b88a1324640d188d888f3155c58143b9909e1af21dac7c30f7e32921d9c39513550e3e416855710350d465d1882a86931ecc5c14085810a0a5a15cc11b06fd078e06d80cf03c502166078a850109094e1bb810506e507be3968708817f252449e805f091a10743368aff135e260c09280be82b702443aa415182a2252c0f782b903de05444a588f504a621ac0ad8a890f7e1af437186e50d750ae649e805f10621efc54983131291056e2098151129623d4129886b05721b1439c894309fe1af4372820703de056c2468949060610b4215816f094223a41a487170d0e1d844ed8457140e1e021a4c8e91286246412483fb013a0dfc161c05d052d0ae60a887bf129509ae02e837e84a707bc0a882530d5e250a129c94b0f7e1d0436d8c0317e61a2c66042378a4a1af20f7c151127607bc435823712b2252c47a87bf0d7a1b145f186e50dc61554246815b0cc2081c4a1886b02a2252c47a8035129206ec0b7842d0856276c47482c10ec2149414f8297013a2b14124825d04b215e416983fb0346168c333423783de21ac49d815102b625644a18949085a10ac3ed41ef8d5e0544556894282bb24ec1598c5682a312340ae893d00be10740f7815112761cb43468aae83df250c10284f705a2027c49689190d3e044a0aec151127632ac0ae41d7813a32820d1c38110c905760ad815d127a017c20e8a8f129105760ae8429129105a62a087aa82bb054449d868d0e5a1abc0ae89430e8220c4155871d0a3a20720aec9490d5e32a43cf894282a3075c4e285190a4605744a184f7040a056c01a848d0cc2054416a8afd07020bdc4d8859506fa0174164840f058602741da8983034605a4437825311e208da0a8c48d02b619840eb89c50a32148c0ae89430a6613dc10280350e920d24424826b00ba08d40d1816910de23a40a883fb03de0a6a135c41f091a19844a184f7040a0ae44d88a05134e0e141c1838f15fa2b14463809704d60ecc26f83fb194a142436780d50ae90d262468661128613dc10282b905920d240308917158a08bc2bc82f706fa103c56b878908e90d262468661128613dc10282b913620e141c18381071e2bf456288c709be09ac65286e50dc61aea161c943040a0ae45628ad70f1211d20f7c2f70b29075e0ad81d7087210dc210815d128613dc10282b9006a123433081ef05aa2cdc57e838105ee26c42ca837d00ba0b242078597013a2b1456b878908e907be246815b0cc205744a181d710d614cc10282b90e920d2420f884903de0a7c02e82c3134e23d425885250af21b3c3b0855d19450d260ae81d7086e10e43a4815b084200d4164848d0cc2250c27b8205057211743c487910f1e11d4333852507060e0457e8579118e2b145a780a107720ed449b41ef883e10e44a184f7040a07bc2cb42c3891a19844a184f7040a26c41c2838307022bf42bc88c7158a) (q (ReplayFast.packedGroup 6 0x138c06184a51172098c0a888ad057619840dd40b9816e21ac4a283f11022205c1fb8793017205444a240b98f121e443c7868d046e22e445682bb128a1a340cb894310d6138c06184a501160f8405c89450d1a065c4a1886b09c6030c12d80ba8173091456282b7012e02e211bc9450d1a1e3c3c8808b047a0adc55a8bab128614942964197928a2abc55c872d032e24ea061c237129502ee271894710d625141f483e1094a02e4396893b019a03940738a2906f60dcc1c08579068a2aa44a140b99172251c4a2868d175614e455785490dea0b543b5858307f625bc1af804f0d5902de43580b70576118c4a2868d117222b205bc0b9016e030c05d82a3128a022c1f487930f121aec346894703861c241b681ef056e0b5449d824500c6065c4a181a30af11bc60ef8063160d0b764a4892705b90dee1bd897506f910463c9842708210bce17782f28d4b252422389970885062e12c81e50315189e0c9893e8bab0cc42ea4611931e25122eac48d152116fe49e841900be292a2ddc9d10de116863c68355123916163d989d68af7250c10282c085570aac4a4406383be018c175454f8a7227841b64517933207621aec35d129512e645c88b7127e01244a3448f8926017c2b98acc824f1874093862688eb0334515829688cb107c20986a487b321745ab43c592961f2c1aec60f13fe289a194c8f512310c4e209831285eb252443682ab85f22afa124c68d12ed08d600b8011081613dc1df41d1883e16544ba837a82e7107c20a881c82b725c421e41298d1a24fa065c6e113c500d601a893f128a05444a040bf928e32741c0866681570bbc17a407d8fe60f62023cce1028501063678a5a806b148c03e80350f262a2201ac52300fa010405f8947006a12b4264850f0a32011c11f87bf1062207c20f822f11a22502023c04708e22514291807d017e251c23e8035098e12b425c84c90a1e146404587bf11ea2a2441887e3103e09dc10c841f17d202ac291807d10621efc40f841f008202fc4a3838111a22502055c0ab128e0a9c0aa8b87019608bc2ba81290b4102ae14d80ab0fd61e4454341298bf20742065c6670251011e03e8235017e251c01a84ad0992143c28c823f045e02fc4a3815b008e13242568035047e11c403e8041098e12e429180cb091a2502065c9410196302c52c81728197327406542358f7e23d441885ba8197250414d885b0196295a0adc041017e251c23e852306b620cc3df881f083e23444a040e185360fec17c86d480fb23c449d804101c201f405f89471276010402c894080fb24e414b4041927a010424689408083148c05f8035098e12b425c84c9138a056c4a28523017e251c23e8035095a12e4264850f0a3227143c987bf11ea01044a286e50dc61aea020c9410326054445288a1112a153c3a389ef0e260b545b4894318e609244e7876b00820e0411783fb0af601f411f4041928e11f44238041103e11dc11a424982a229a4121893b045e15e441882f708c9056e492894708fa0c7c4a0819302b6092435789408493250c4ee88590a9e2da414d8159158629b20adc94707020bdc2ca82c8817f1e242918a128137276414d405b82de0b4412a40558cca23e201ac9410f7e00d402a89450d9e148c47d82aa806b015429188e1006a1e4c40c403591c200d402a861101c2131c25c85230a1e146405f893d033e107404d805a817f064c4a286cf10321a9440f8947106611f4024835b114a0e143898c950652250c4af8923012e0f3c536403580aa12340c98611017e1dac4a286cf09721324291850f0a3227143e5894911f600d43c582ab11be242c39b894301d619a40b7835d1216250c246805f05a209240ad84fc86bb24f45468925103e251c423847d00920e0c4af8895089e2a5a155c8ef11422062092c6b90ba9019e0b1875480ab019c20f8849127a184407089c510ba01544788a8480ab25143678055128623dc5374067883e123405f84c7097213244e28067083e064c30880e1098e12e44e28125063e0aaa092c93d0066026c02d4067928e0494471858506ba11d41e282b7055626bc57f867b1066107c4a482ab060628cc35c8af700e2019a1aec8df0c2202fc4a286cf01c212e44e28533127a12344a482dd135e2bfc1818171150a30e435c835c824b107c30880bf098e12e426489c5024a107c24683c515fe251439282b703261dac3a5804303d21be447b882e80b7016c1df4125891a184407084c70972143c28c89c5127a14cc4a18125091a271457f41258f7e23ec4a482dd135e19b4181848f02e22a1409283bf13da2c4c4b480a1000616fc16a8516905f11fc46c474b88ea0a6c20f80a50606252223ac10d01d627321e2c48d0326251436787110aa60f1416a8943119611d414d8c0b17fd11d60f284748c2302fc49d85858ed61efc4d940bf817e20c449d87bf158e2b7a05fc7bf017d11d60b181de84c30d5461340bf928a1b3c291881b0e96148c40f80bf127a206c33d841f128a1b3c25c84c90a1e146441782d50c221d044a08943032612343158789128e24bc23a81a3080e0984452830d02e21612417c9450d9e148c40d88a50e8d1d2e49d88a5184d161616d86ba817f148c40f881b128a1b3c2c2893b017e186c4528746817f19ec2878519138a067c05f89408b0b251436788a5184d04860908ac48137) (ReplayFast.packedGroup 6 0xcea488c2bb06f91f3e63587ce921f20744fc881a8d6b199435a4557906a155a47ec94f12791d2e3a5894a8f9f309465d454d951606f211bc1ed0a9904ae18e823680a724f4029812a8c531f3c49945c78c5220042e348f98d26269a2b1c5630cad23c616a874691db1e4416c488b8852222a2a8c9450d1a15420ebc1d7128523963c48b3e91c71e4c43447158e2a304246acd45100a24da2abc5571039233e5778b169197031440c48c592921224214866c845708ac49f453f89e614fa0f1c56503c522764a286c3113917c61028574826b01b408e85f10269230e60f8c7718c62c7a456c93d0b9e21243a08620913b251434687128da7022c5178624827f1e3c3c886d2826b04fc09a474b90ba1d2a378c6f11133059414d488b88fa0c7c4ef43b992961f141dc474b91ee0d7a02ac8bf00a90c9623e83250e95220e4a3847d009219f2434c41d06062b3225bc947105a12da432cb2f0576085213cc665117209e242cca19053521560a88427127d20be03f8ac489a7252c26984d681db2af40768aba822724f427b809f05a2174408989a905351a1e49f86870d591f8e27c88fe8fb7252c2148523170116ee4a385bb0e0d013e02789468f17144c4a5475589ee175a2d2c94b145e16923a5c1930d1d0c4e19883128e6f24ec5428aca8b7b1c24388894105aa017c17585bd032a24fa386c76b06b11bfe2a5870d12851be6214894886870d0c5b582e1148a2d145a1899f16d913ee4a484fb121d0c6649d804b06310c8e49d804b06451bd660d894483bb2acc0ee46f38e821bca376c55712211a6e432854c8d2f0c7447e4421863a1082077c0ef127d127641c849c8a0b14144a046138f662e1223ac6db138d10b623a893a866f184c21641ab83560cda322c727170d06be0d7893e82ff05fc49f463f96b6251a1ddc183077508a6114893a8c571b6c63345df8f66275a2e6c7cb14bd16860a285a0842b18ac4a04209841208522e5c493130916a664a89448a9f21544a240f581ea24ea2a4c645127913fe6138944884f0c7c213442b98ae24ea1f0cc531295099e133894a87270aec462436f8866087451e435f92961bb44fd86bc868b153c4a240cb8fa6032a19ccaaf12890cd619988c2833f0cd40cf432d8f721732187c7b90b950b7627c83c0850f1f6c334411182220c744a3422b8092215a0eec69506aa1a4c16b8392822325041f283f503ba24f404f82d100be04420eec1dd128a1a5c198894903ba1e4c1f683f305ba2cfc27c84d110d622dc4548697128907764a484f905ba0cc41f983ed07ea1e4c4a281dd005a0cb40ee8331128a0c3c0af87d10f261614439884b063a0dbc42e8947105a1da459f869b116e1d74383822b06820a1c2ef88cf11890c3e4a08331128a0774187894909f20fb43c98b0d10e628cc04e836f12ce23545a8432d9296134426b886d10d6138c150809d0dfe22dc04588a906aa1ef4472430f8f261a5459f41dd87da0f944a0894902de13e4181849309420dd40ee80db0b0a01ba16ec333065a16a20f7c04b01e503a6074802f061d035e1be806506e500a6014894b102e1e443c788530a4a2512047c85d169100a64a4893b1282205c1f880d7128613d41fb803b0f1e1e444a28525040a023c27189c109be01ac49f8789128e0b141f48793092605bc476857b00520b54168887b10e224f4559862b172607bc5204029928605bc249803b0736002457d81c314361cdc28682ff00520a5a06bc94500d624fc40b83e90f121e443c78c1b128e24f44a080d7091e0bfc3558c0f067107be0508bfc837721a449f419789ea2522073c63f129501ae3c8878f00d625143468196817325143468c9e80d702e4035894301ce217445c89450a6205444a040e787e20fdc09d406b81721e3c3c883f107ee2274073889d01721e3c3c883f107ee01ac09d8943032d039e49e80c5128a065c49d894303de149409d406b913a226405c806b102e039c065851f0d762b640b882dd1281039e3c7879101ce14944a240e7913a0aec05c878907e2205c1fb83e90f2621ec42989411286251c10280e7094e1422073c943040a023c4a440b98f12251c3c7879107e2205c1fb83e90f2621ac05c89450d1a14940cb81ef128224ec07388b9115a0aec1a284cd096206ea1a2c52510a5070e5ee830306f902e64a2894b0d1a070c34687910f1e065c4a0886b0f12251c1f4879305aa22e405c41c38a721cb449d892b129102ee27088c68173252c4a1820509ee14240a880b7857622b2035c94100d6081c4a288170f221e3c346819712860814429406b81721d2416a80b7128a1e243c8878f0d1a2eac0cb894707c22d444a1808b12920aac249816f146e15e4022c06b008902e605b894507e20fdc3c8878f0d1a065c292813b128502de05c80b7128a070c36586ba8173251405b8725175502de435894507e2205c1fb80b7040e1e443c7868d032e250c10280c30dce13fc49040b7816e02ec05c40e78856252205dc94501160fa43c987890f221e3c3468947032e250c05d80e7128a1a3443583450576123445c88ac868b02ec3c8878f128a1a340cb8789128e0fc41fb83e90f2606ea073c94b0a4a2eac0f782b71276034412080cd04b6039c11bc3fb06f506ee4a1852d0346198457e852510f502ee3c8878f128a1a340cb8789128e055c43588170f26))))) (q (q (q (ReplayFast.packedGroup 6 0x2594171872705960b1c5688479113a15444f186cb0e1e185c30d8557102e1bb411187630491278e346853888f30b2c1638ad10aa21b3439389e30d96186c23c49e38d1a14e24b2cad3058e0b2a3b1c5230ec522760a2815f01711c5642d81da8a2f251428b830796b20d0c171882317a20c1c5ef89650e2a22724edc31d062124d63cb893493670c1c4b28bde92f32f7c1834935926a0c1a4b2cb9f0db92566163863c913b2e7c5cd827090572f441d589590016208c4158797173a2e444b289450e822cf455e838b113a28fa4b2cad3058e0b2a4accb59068522c64a18ba70a96221241ec943174a1a14442482b974e250c005854b0f31208e0058b9f0f2d18263048948901f1d0459e462782a2189a3a6c4f912910196032829a83af13340eb886c87a30adc384414390da22c203eccc7108612ac5408d45101e25e403e882b028635346a78991107a281c1e845e78e9a179a3bac835121d1bd63928bc0813324f420c80988c571e4c18d8249128d179e6478822813324f402f80988b8703742ba4317927a017c18b45a982ae022c3748a52885724ec024842b108203ca0fbc94103ee170a28bc68d0b5106c64a0849302de06c4168805f0a2d170e4a082d112c914de4828bac898b1dac3b486ea897b21ac262895887bb13cc2e142ff83da2502065c20d18f5028e4a4830113650196032806d014502ae5bf8c770ee900a60148205128501ae169849880530f74150821101960a5c42e8029128a25043c4894700d6133c25e84cd0f2618ac4a4849301560bfc4cb8aff0cc2070c49e829b083e277426c85fb10822c2a065c85d005225141ee89410f12251c035893b099e12f42668793007e017429b893d0aa6032c15b808b0c56252424983030a8a2bfc50283fb1082136407843dd9282081c4a28ab30e2624f44a4879310d101ae4a48941132e01aa0d8c94100be124c4ed406b927a06c44a28ab300d506c649e81b10b9208144a141b1840e179a069c493062101ae4a2820706da1d044f140298f12251c3c78791102e132426784cd0f262514035893f042208141098029040a250c4a084cf099225143c489470f1e1e4440a82070f2610040d8893d0e821c4c34989490b56275a014c943127600a44a08a251286251426484cf097a081c1cc83dd065a1bd4520893d0142034c4fd4a25956611cc49e80d30832303c4b489489433252417f8abe80d725143c489470f1e1e44103868d0aa201ac49d8401040a317c4a184731279283e454879306211b863c78791128a2acc4a08473132e24f20aec93b010e05720bac9450d1a05d22d3c6e10b4d11ce4a28ab90e250c9e193852308e505d60ba894491a713144694687929218244e94565927e05240a288bf0aca1a1a504c2bb00c20c42385c70b04be250a4fcc2bb0916229a30cc94b0f6e1862175c51705d5278621488a893a331dc11287a5179e126a46aca8111a926fe0aa85f08623104c18846578cae251a4d5c41912d1175608f8ada8a6f21a44a441058baa0cc420c805f020a14da197c2fd065e0dca49ac7d717bd1bf64a389bf0dfa2e5c49d48dd88261422283c4d7138a141a3d0c79302222a22300c6951471126624c8b368ad324ec41c876911ba15a4106829c8bef005c008894b0862108a281c9ed088d04264a089490cd2140c084860087ff10cc49a42258f4231dc641421b84362b441638a3f1822274210dc21b15a60b1c51f8c1113a1086e10d8abd071628fc60889d084370ffc1028ba505c62e445cc8baf17a22fb45e28bbb044a24fc4e88c1107162aec15989f9128a1d044a082070e221c4c4f086930bee17cc4d5893f0002303c01e8335006606dc574821a935726ac1aa43ff93f225143a083fe93f70a5c2058bea93f308144a14235883a027c17e82348ea30e2c3a849e3840a250a4f0c93f040e2cbc38982e315a632344e8493382de24ca1ddc7270b7224141dd49df8a22146c4aa454d927e0b142a649db928205bc52743c98f662a9a086c0eb021a0f224eccb6113f9275e49e8c7d053127461028bd117dd273621a88a8933f0084011899e938f1f0c1ce881a8b1f022c2c749b383320a5a4d7c7b30fcd255e4a287410e2122ee4a48493135d06be4a38789127e251c45d81ae910b2ecc5e44881910222144ab4397872e238e2e088e68f9b243c40f87cd0d75071e4718a88835f24ec4a388350ada2edc0d781c69357051416b85a688eb11d449e49a98826068a4cfc413025526660f289ec8c0716e430149978f2621a22d5c0610f260c0c209849306e511d639384750b56032a420c8330f7e207a399c7331081263e3e08c02846f2d644a0893f168a08da4c2c2c910621e4416b881e8d931f0c364497788260dfa298c8b90a6125d647a87bf14aa27023e7c8f517b5106e20d89548f032894579453f8a7e252a099c1330f011bc63e085a68c03250c0b78063146e328404886f0822b31dc3688c830f42283c2a08b7b19a21ed405487f319c612ac5408d451aaa18ec08a837117ee18046a88d411a5e050c66f87cf199925c653989db10fe2adc0dd496985fe2b32499c9331281253e418832d0d76243a49bc6bb103124ce24982ea925f31644a5492790d611745a5492387f6124c65b88588ce70fec17c83788b8f16d42e3424184820914271867289e32e544a3400989e21264004491d87de) (q (ReplayFast.packedGroup 6 0x215218cc93f0d1a0c643d345cd957a2d643a840559172015218cc185123a0c6208acbdf0c1a0452236c19308da118c4418714884f10a421345af826222b2026c04d129113ee4be8bae89a320b44d7449782a224fc42a8411116e12da026c04d092e22dc27984d10f5613ea268c78903122854454886b09a113ee3c4882d0fda1a4c4d34497809a278c60f409983121c7202ac7250d1a1ad2026c4fb0ed2241402a8943009a24ec6248bdb1542055c32f893f092e10c421983350b0a026224bc94302de19445e588eb128605bc27a8335125e250c4c48abf14ce22241828c4d0efe0b4424b893c89f721ac42e83e0892f15fc137439391121d9216fc85d05bd0d062d787b913d109d653280b880ab013402a83e110d613cc1ce89a91892197c45b853f0b5622a40c484250f561d743f7816080ab1b0c2e6404d89e60e744d485ab116e0134367885d0f9e297c1468341009a21743e786cf09e60e744d48a5f116e31243df85ab121209d4026885d0ed2015449f84f3073a26a445b87bf0b56125c2148327105a032a13acb3f115e0624118827510de20b45c64341868222bc142828f09f6244c3178392868301841894231850a08c41c983410c5a2322193c193064d013645b83e110d616ac1ce853f115e0aec269806113b6013445b882d0c72195c0c2891d06451bee03082bb05d509e662686fa841f24fc34688b90cca09e4107492d925a27e449f4a2785ae1012505c0ab197524d65b0893493f306541a2460d974e18344a1497d8b1627c4600492d8d1a0d12398cc010e611c3e3658693190d0e5e0b986c3128625240b7870f0d9a1b2c16a872700c21aec4fc82eb072e24fa46ac08307f5026649e86ab01320a5a44ccc130da5214603688988fdb22dc2e088a88eeb1e243ba467790b61aac2df45cd91ee173230acc710dd90c36635830c8c1b300452c45919802311203ccb9900f116360ca87088b0331dc6368a0b0e7a31fc3698cd10f6a25f446a455b82de124c175448f92020b321e3c93d013e1a8c0298112867b252443488bb12cd0c3634d8a26852b2f444aa42838fe624b2130c5910b0105ce0b9893f0e4e2eaa0b9c1730f120a0c30a860d061a0982141c831078e16e40b9848f067a16344288769116e29dc202855b052a0a0c3f6867694ef24143e082d70b8230da247c18909fd05ce16a806114ee05cc3a08943126625220b9c48f02e62522130c831104a1ef4130448f927a265c4a443c7833a066c1e34173906224f40b9893d128e0c0c24744db929613cc21484da95071d046264a7d832a13fa48ec91d0af929de59784fe94df0c0c20e848e94d72524279886d088d17665f185830bb1297e3df88ee80cb292c0324a0d92862e9c2a58c288ddb316c50686ec94b7152c325492d950624b252ccbaf12ab152c58448d5815212ac46a44ed97222592272c4ed09ca255252bcc251881294e49d811f195d293e3418cc71999291e010801f00320adc392872d017a24ea417c0ad105d290e34988a887cb1e4c20f83e5103129061ba89c3892625024ddc79310660f7c40d473f96e62502301c83d17221f5a1e3c7270c050f061e089bb078d0536007889102991906636864089a31f0c3df84d08887252425089c3088508ee0a88335127d080e101873e81bb037411d446b8926017c20c846a947f0084011831d0832248a51ec839171928ce6a688871a9d0c9e23e832692d713cc4b54a31959e0e244a34a2b866221a239eca250da11c8e391873c944f1bb4512cc7718fd26e61bc89b906e92876159893f04922512507c383081e0df24fdc1a30535278e3df87c30a7d26ae41984011035005e00b801512ce26aa4d0c2d70b1115c639c86bd040e24c2125c943013e24c44d0824a809f15c4027438b92920e744a583a110ba23d41c5820710a50e2e1d0839d0e7224c211cc38b16ee2d643a84233846608e407942eb85d625024d9c071194126a627188f709ad25e62b7869917f125966228b090caa152c3ab4753927a2b445118752926b27f44f8802e90532114414882492072fe44f88616913b0c744d448418d7221a21e9c52f10d10f3642d83cd07a62a2a0f1c1e3128d208e279830318711ea62798a308cff19fc623426584ca24fa3cac63d0db91d6e3b4882d0e0d1d5e5d28bf88e63250c5d3854b00f32ebc1b5407380f201ca017c02f16ee2d6462e42ff8b16300417f8b428dfb1e5449a46f5801618f43cb883d12f118d631a86fc86d325641b446ed99362dea369cc9b16f91b4664d87a88d9332645be42258da2089234dc6d11909126e24d82248cab2f1c5f6434386862e72170c2e1173918f61708b9e80170b84005461b943a1d5a30bca1d0eb5162e50e8b9a87170e2c39842c7871618f2017c2c70e6100ae015802f06e5125624a8a0e821304244a14337828a1b4a0a1c01502850a2619b869a83ff0a240ff83930caa162c46443dd87ba2522194c3291295169e20088408b430e74364453190ba14c21dcc90314f9057e0af83b8811f023c4a545578dea251228bc7c70b4d141e283894a88f305242d042098412250a165c8490f922092111c223157a0e2c1658bd104462af41c5863d05c211e436183070e4a1a34384422397a2145c4a5882b18c6088c2ab8ad3058e18f417084790d861544183455797a22bac23c8b59068511e641189b28447) (ReplayFast.packedGroup 6 0x1044a588bb06760af443884f30606124c38981890dc21a4c164817305ae107c0f481e5052a01740e5840b13da110a1c5c93f0066250c3a086c3129201044a5833b057a21c42798413073a2724288851b06da25ac1e681890d2605ce49f86c7120a1b8414c85c10ec205cc024804b097212da19dc93b15d50a9642181d719a10a0e66387b119a232cc18641d7944a1b4a0c4c69516bd00ce4a186c3127a00cc020894b12920624434879303ad086e1c38074806731dc5a28a4515a600bc31e883d17a22f7c49f81ed164a300454e8c71127a24ec4e58abd0dea274420e805f12862e940208d891296357466389491a7a06240198493060621a4675894706ea1e4c4168d2b116e25340d0839517ae16045ac876e843322dc0d040339292208c2798303092622ec20e805f063600cc1bf886d08162bfc5ee4217927e07b45a282168243331c66887b11a7a252469580a908b2304c69582e903062f5c09042178c1a086c62e893115a1083e365869309fd075e27f869309fe2de434a82d6838f35346a78ac91652221c38185b70b8a1a8431985e08243254414140418082085c49f868d0e4a25243578493060605bc27c886b094223dc47283d90cca22e410789470f2621f4152866115dd018e17b899e8083085c36788fb0cea25243578493060605bc25080410e4e1634466893300c6181c02e812108260e843b9412190d608640eb843a8083085c4a486cf11f619d418186af10d624ec020841307420cd41df809d10da2462020c2171292071c357886b02de0c0c24986cf08761efc45d8431183e251c3af838b079e107c164884d0f1e0fbc10b89490d5e21ac21d88bb08620c0c3df81c7183e251c1c583cf083e124c33084cd099605bc36786750942010416a887b122e0cec0908a6c87df0bac02e81d7067611ca1e7c30309260dcc58c82c287170c6c1f28b18838f24f4299838b038e24ea1d0c39d0742214a1c5c4f906060e2c4ea43418e82275a192c3550689086647d85b910621efc0e3821908e9085e1a0841312920c0c4a186cf11f60f3c118832304c22bcc1df80a107de1b3c47d82310646297c48489070e8201043898553156607741aa871f0e52187410b884511660c9429043ef929206242b887c506aa1e6a1e7c341128624f40c48aac8683250c3678341129229bc4cb8947167e1a4c34a851315aa251a1a0c93d0e26154c38f833b8d261a5428986cf11ee2704484890710ba1d6455989a706aa209c25187610d120c9643f8285115d0c8e4338c34850323dc3b84261873a0e8439c42318f8e1d620b9cb55185d03e626c85fb01f1023e38f8cb080831b3c02081730e4e1c4203ec755079e0f32020c94900fa018442e8041092a22dc09f894680831a54349804d145e0104047894280831a54349885d145e1b3c47b8a5f00fa01044848759046209844a3423192922f6c2d58a0104621d72130c94900c204fe24989da80fb1efc02086cf009a023c4a1874106da0104030807d0099023e35784c3011d01f64a4830309262b0414a8947128615cc35782c910d6130c09f40418f7e01044a4893d132e0f62020c6cf008205cc36787270a75010649e893f008206544a488e514de251a020c949127624f4191885d169213244988041083a01f2020c85d0082242449e86cf018a157c4cb88cb10360a04192869504c101f6191885d1692131c49f84c312921b3c47b897f1276018439d8587127a01f442e8b49127a062449e832310ba2d244a48695099224c44cb885d0082242440c881b104e098203ec85d127e1b3c4cb88e51152251c24284b900f90c9642e80410d1222a2191c6cf009a05cc393853a86332ef43858bba8613008c01082cc830705e40bd8a30830306040c18a3085d3006400d82cc852b1a4c3ac838f1566251c2b9881884eb22fc28a423389220d02111c94b0d9e10bc35741a592961b3c3a5404d809a252c367885d065106863ad8946833b2b7434c419b8c120c920c8c1a503361bda0c4c94910460cf20c2c70305d104564a488231176210203ec0610e561b7c16a8546809b013408a804d030a01f403089490c5906161028942822b251c45b882d0f1212dc31c81850a520c8c2be83ef067501f64a48a6f127900ce0c8803280ab1ca445a85a2809b2af4163811503422db40c48b5916c227f431e819b009a251c02a8b450b9a3004138893f1276088c0bc817b146231dc3d2857f033a2b9c6318061129201f40268947031201844a4862c80fb250c5d387310362156c5d78b1f17a22b4414a8c91061226745d186c9197a334c3da82d5068a1a4c4a484271aba124c69e830313b615cc6758d2b059202a43c7826f196601f20c4c04d128e24f45378948822b013418c8115009a06244a3418f8466127c2694189929229bc49e41158312252469e8cc703da32cc49d804d128e088c6318abd058e01842138493060635744ed8ceb0ae60b243c9818f0f1e198458a895117ae18b45e882751a562d641718b450ea21e5408a462d8926276c181857305921b1c55986c30e2515ce20f8573140906264a488490f660c3c02689471276018424981891292124c424830f009a251c03086c30e82276c1648ab306d906264a184f502de0bac16a892d068a254c0c4869315660d5455285350eda0cd418e892b060a10cc4368379093e2352236c94708da))) (q (ReplayFast.packedGroup 6 0x5bc139410985ea250c4a481af02de13d4249818d043a09e205cc187006602e43498695035a21241878aa48173061c01981a5128e066c3c78791162a02e449e887b021201241e887b3146a09bc23b82a305b620cc0b880739286252427a855b00ba06bc57d8073136603ca0d7c94910da286414b4109817224f4084819b0f1e1e4458a8187006624fc45c88d704ca1d14187826f153e07fc16d40b9830e250c05c81b1129106b629989428173066c3c78791127e02e20cdc949006606b40c38943021206c40cd41ad927a2124164419b92860b4401981a509ea05bc45382bb127e1c9445c8b5704ca21ac0fb8669088a2ea44bd8c4d1675061e4a481870066066c1168ab28337061c34980330d2a1f240cd8a6f128d066e49e88491031061e4a486c3030e29bc4a34187927a1c4a084c9471292042402f831f0a39042601981a5127a252424580330852061c0c9819b068a0b543a081091286087c10e8a190a09061e4a48429127e061c3578942830f24f40c3419b90921a4c45286950f92206204cc72708f20e5c04c41898926015c10a855b05aa27e20b9c30f041e184a0b5c93d0e4e00cc18e849308d616f40b789431546124c49e805f0e4e2cf419c85bd05aa06541aa816b0a8e000433b40f9929206c449e40418d1a06ba01cc93f03ce0ac46174033807200cc020894902de122c42e86cf0f7e0ca421783dc808301040a8803280b32f8c2798b30808306b4019893f1292250c01c80f90082109c0b94041808200e4367885d0a01010602080f9127e00cc0d6893d129201641ff8939033503e607c8947035a00cc49f8943007212f42088a12830b0a6c17d850281f300e44a3894303c208c40c483230ed222dc10b8947116e1da401c88fb0d9e25240f0894304620c8c579826103122bac3a0893f0066122c02087bf0df2258458b8b4d039e157414c8305000210f4223817102d6061406680f914cd085e5a685a483c300cc4a48a2b127905ce36787410e8e05cc0c48693050106b601c86cf006600d45a840398072054401941878d861d043a44039806625244a584290d5e00cc49f8193007201044a18187033a29a40ab81ac830f252c019893f0326252401c8041085213cc49e8059030d06b636187130d8e24140b988970f060d520c3c93f08fa252c48a822b0816089a01cc0331296252421486af007105ce45187128073250c019894902e6078449e87411296251c49f88b70852104436184f3105a125c48287690c721b1c4e988c502e224a40c28c7b111206b41c988750a6e00e437481870dbd07864a5841d00be0c0c2458373117614ba0b9c1731296252401984290d5d071e4a387ab0ed2241441688b70b8229dc06541739296250c0198523038e251c4168172838f24f408a8032833b1b0c3a082bc82e71b1c3618713031223e2090c3b306e9044e27c83130606104c02e88fe813f32fc1254041813e155c020409f806625244a584291276044c4a4809f127601043938baa822724f457586af1285027e10386c312610106019893f1276027c3678041128e044c27f88f70e4e083c51686950ee1044e0198949091610a401a832708222a2204fc93b013e252a020c93b013e044c3678033129213fc41a8041127a2bac4a182230fa61f441aa41139276252c04fc033129210a4357894315d6045449e404190d21efc33d4033806601044a589490226250c357816f10d622e4346809e822700cc36187251755027e41d89cd0f1e02e2049c6b70d7e0672037ccc70549014e1818d3a806701bc5a28a45008236244a58d5d17a22d6418382e30f2a2f7c019839d0f8633ac65989d1183e230c2a089470712316c4a48d3d042e267422c403397a22d14522806f05c61e545ef830716b201044a5803309ee24fc6c48d5d00a6252435788bb09260c0c0b7821710d610c42218225120a024c3c488b714022f6c02a88a910ca25ac577409398c631ac34d873d012633ac63b899d18fe075c65981208127104c19a88fe80a7014c01980411296024c209811112921abc45d8431079d024e49d872709d620c410789850c1618141a2871b0d2a269a037c0530d8e1b0c019804112961c4c0c4869315660d5416b800100aa01bc1ce83a5071e251c4a488bb06360f3a037c0530d8e1b0c3898ab300aa1a4c4ab82b7101e24ec0c486f30082252c01984f7127e2524249830302de0854221899902e5015620f84130591014e019853312761c9c18b8041129624f411a809f05a2107402f893f09d6024c0298055006614cc49d872709d624f4168841d00be24fc020894b0d862cf453e86ef078e1c6c48d8a2080ab01541d28a2116e61e4c3c489470d462fea02ac93d013e0b4427b85d10226216c0b1868b15f6081c5b981e0806700cc0378ceb168a2914020894b128625245758abd047218f402a86c7067634ac1818493117634f43618685174a24fc0f68d891aba2f44389875f03121b8437a869316b20b5c1648b230ea20a5420f884b128e318c600805d06a6102c4b581c684ef25240b28b33088501be4a4804112960e7427984130066250c49f87410d8609dc15e88710606124c38981890d2605cc0f481e500de27b452081cb094109de4a180330e821b0c49d8c870d2a1c3c3938905106216e41dd82d70b6617e413b829c867700cc4a186c7071624fc3a086c31292) (q (ReplayFast.packedGroup 6 0x1efc3c480ca857b0d0449e426d812609b2140c80105010ac634a82ca8557251c3b488b70f12280c2fe837314860b5c1828c030ab908ae6308c6b18fe2e4455d822b12750aa63df8a3c854b251c49d8945129222dc3c48a21101a2b0429f8a430c0222a2151c94710721da445b894d0e0e124413e8a790fb907164a3883910be218414c8b1d0ac505f60be819103890a5649d893d14462b4455d8b9900ca2502143c947127e24ec2b68839086d0a062da87dc84f300644a1802111d2264c5df427595762b44114890284e724ec396856684df1b8c349870884db0ffc411829683b305940ec42658e821842130c6730535024e249805d06660c42020c93b127e1cb4020406797222d0c11c8b99127e019c1d68b0907ae2e444b28b090dfe024a128c2570d4d092e36d871284471a541aa8525044506065688c7717ce060211dcccd05d22fc20f9c72d0d1a0ce20ecc1f303b108d61038550820f041c1ba423185c20622115cbe1182608ac11884d4845731846358c7f045508ce103820505e108ae6208c13091e179a0c0cb91157624ec5e6822b03020a9c48f8c2c84630a9c0c085fe84572e445e6830905d20b34136822a845b316c376830905d209b4584422b92020d1a114cabb0ea624ea113cb91131a2e3c4bc8319123e298a111c5ad0c51087e248849c843b34f4404416b929234f42ee816a843721744734217927a1054195407d83d207940f581e700f901360268944842b22ec21141ad835a08e2107cd5d0c750826695898683ff21ac47341e383c61fb20fbc94902de13d43348445167507866598bf083530ef40d441cf8926254a0b5c7f302d506b64f889d88357053415f4183999a060c5f84065805e27c4032419d9aaa0afc31d814c830b34bc0ce416b830a2cac15f8d550c7605aa0d4ccdf055106965408804833b2a046a3419b99a633920c7ccd10f6106366688ce48017002c3cc418980161e5a0c2cd870ef105ae6c3877a82bf36243bc414f9b121df20a6cd890ef5052e20f82d50d01050e0c28948824f2f8c5a941058d7218aa07cc14b066d00261698008819b2c444a240b98746050a04cc7231289019e033861a810705240af40678472162a032c36913f90136019804d02e6019407c806680cb01344a480670066019405c89430d860cb4575816b128e22dc3b480990f12020c2e08a428107251c41c8905129a0eec21284910fd10136019804d128e019c041858501f1020e019804d128e161405c893d0106252424983031521020e019804d128e161405c83f3009a019c05c8793128e22dc04189470ed220b4604408387be00cc4a18067127a02e419a81a5018a0b7c082894880e7254c1ba8b5d076501364a4849300ce02e419a8905006606942008049063a013427a816f011e224407c830f019a1ecc2c2818900e60654346869506aa2acc2e087610a6a0c143b684a1086621b424f808315de29cc43f8ab70cfa19c2039c949009a019c03280b900660694024831d01f206c40c48585066a023c448816f09ea1004249834505aa156c09380b9006606940338049009a03e41a2874105aa0c3c4a4816f08021e3c3c886bb162a0a8c1e88072824f229c093886b0556066c33441279292124c45388a9156e19f41ad819b06ca1282066c033061e019c05c8335034a023c448894902de13d448280c91256033417a8b7303122afc151836f029e0c140ab829b00b20d1434a83550b8210943b08535112621da02cc2d51505013605c8033128601644248127018a0fdc0268548824f250c02c8067033a1d044fc80330b9e19fc42480b9063a01242008949092603d45248127009a0f9c4a9892280b300cc4a186c301720c744a48067034a24f40628419043611ac0a685110a3624f402f894909260c0c02c832b06fe0a6c1c1838502ca2f4c22984a0829b00cc0d2822d0f6602e418e89490926019c19a8697054606341a786bb15220c1429a8324820b0ffc114818e81cb15043d7408f929210c450c406780ca24fc01981a51292019c36586cd0d861aec4a18b5702de10d2033c68d0e4a1c22032c0b900ca00cc29181a480cb00cc03380650b0a24f2033c03300ce054449f80b904760cc404789470dd6100423e804901ca06941ad84390b2e224424f80cd01060fe41b3846c80cf019449e80330b0a21544a34065806606940d480b9029a023c16880c5006606ac082841900be23442c2848d00ca16fc03341ab866202e20d4c0b903c2251a0a6c14d034a00ca0a6c93f035a22fc3b48665120a05344358876829b24fc3328725035a22fc3b48905011e02e4019894909160a1c34681a90d5a012c0e787bb07520e9c5e581ab111229cc0a641cf927e22fc39286650352159401982050cca24144a4848b050e22fc3b484bb04ea213c4948232835b06b4019894b0f6e1b3c42941ad928e1d8c05c408f817200cc04785230349023e0198943011e24f40e781ad0b0a251a0d6c151127e109c4a4408f929200cc05c89430832054449f84c50c4e0cc40e7890508521a3c445847f128e20b41dc88d10f121c1c047880109a1023e4a186c30b261eb4331820d10ea228c04781ac83c308ec42a84390d2d073e4a5890b0c3106b64a182090e8622020cdc93d10921bec2a48c4d1676094205cc0b900661ecc60f41878e821d22084c05f12860b444a481091286) (ReplayFast.packedGroup 6 0x8d437186e50e2e03bc27e856104be0a642e3876102fe0a7204cc94b11ea013c4a287b70c1e250404f8948810725244a2804f12961edc1ae894303622514027894b0f6e24ec49e88530dca1b8c30940739722250455d82c716b206b45cc8ad104520652032c065128101be18184130fc5013e4a08949009e2ab404f404f9276251449e89411296013c0378083127501be4a186af10d60ca437286e31771013e55d82c712822d640d6863d128a00cc5c887d717a22f7c49d893d14462e645688229032a013c5a2893f03da1354636869b00e6020c5d389430a96295c0378d2b0dfa089439e8cc703ae063c33c894902de252c47a885d0f02357400b83890606124c209831d0f7e2d441fe8c7700c604fc3308a0f040e176455581cd04f20b0416981d318ea21640b58155056a06f2041c94b0db6145c132808306a901ce4a08945127a013c49f894900e6250c1808199022501ce4a5893b0db61d0428b808306aa0db2027c93b128a24f44a089491296005c4ee894309f2124c18e868d046a1c5c46e4041931a0eda01bcaff0285005e01b82071276005c04c894b040a08441098943128a01040398948808301044a289470f121da445b85fd022a28e44a08a2102fa25144a387890ed222dc2fe81151472259c4a08835086e013c4548a03165e07044a289470f121da445b85fd022a28e44b38a27083e250437882ab16ea01744b141c1927a2a445808b2c833b07044a54073928202644a58037033a251410289430422005c103894712760f4c49e86f10e2601cc1aa419d81321f6c4a44099928e00dc10389410f7e02645a88213067a307a04cc93b127a00dc47a89470ed21efc10388b70f1221744e08873105216ec4a28099162e06741458290832b13b40f68066802f25244a28041128e1e2449d8941106a00dc1038195040a250c0e2893d128e005c3ba41c58e261a4c158419592960f1431b8943036224f200bc2110426259c4a388b700be005c5b982cd032a303a0e0cb81012621b20cac6ab0c6906464a581910dcd00de49d8947006e25140ca894b10ba22dc0c58789022a252c28989470f1220d445b885d11ea1da40654195928a00dc4a581950db62d420cac949128607140cc89411276251c4a280371296071c49d8943129207140d8893d1282070401b894b128e20d43e58a8d0cf613e44a4894302de122c1818465012606541be41c78d5e21ac0e38329106a1efc53d41c792820c040898948838b01044a2419d91e622f4399405182c601420cac943091a1a1c21f86b2832327fc36041818606035a08bc9490606124c250411590c2290a01bc9470f1224ec01b8769116e17f40e3408d929205bc4694007855a001a039c1770f7a2ac201bc945011a24ec4a388390ed222dc01b811500e624f40468287128206044a44115983e1e2421b85fd0f7a1f0416b8117009e07141aa8a43138a11c422f811512860ed427189cf03fa27bc0db411596ea24f408a89408303208c43483ff12cd01ce4a08949128e1da449d8037011a26f40be8413050e0ffc24984f3060625ac049819d011a104c01b89bd12d6146c288828709e627241e68303077e251c45b893b0a4605f4049849307fe062c039816f0fc6091c000819503bd01ce4a3878918c224ec01b81f314460a1c1ff8947116e1da4291808d137a05f4279841306060efc4d28ad1157608dc6358c7717a20b1c5c882e1052a09c45ef8b1f03da2d145ac822b00de32cc11883ab093615041418cc7174a060463a83eb12d6357427885bb11522cbc0398191055217b42a941919a56069469e8190833b250c0b78b1912ce21b406b87e5119e11220cac195163506460af8d2b165606720bec41310d610d40e28949117626540b282a109e60c0c4b5896701ae050a046c9451276251c01b82870eea06444de8523011a177c4a3408d928225241ff89470eea24f445b80170d56124c0c5841900be06c44a1832d011a1e4c3c3850d04a62ae40be408d8362250c4a388b70eea22a4521808c8323251c41c876910d607144a4832d0b5a1ee462a894283171a543c688a880e7124c4c88c1d00ae01ca0bec35506da0b5452582eb10a20c2a046c695165e251c45b8769065a10942dd875d060a124c02f8a91039e26e44b3808d076501460aa818a806f24ec4a388390ed2252401b84f5116e0a940c8893b128e20e43b4803712920a940be89470f12251401b8949050e0a9449d8051073a0a8a0c8c39d124220344e4820d17b62e243c4894710721da445b894d0bd216ea0bec86b038a1f943288c6880a306c43df894710721da447a87e70ffe217445b893d00a21e1c3c68a870fd61fc41068b8b0b62064430f40518f7e251c41c876911ea217445b80ca806f24ec4a388390ed222dc4a482a5059609b449e805112760a944a28949059609b41ce803680a30e74279880d09a627242718bdb041a05f44a684f10b7609f42b4829d0bda01420bec789128d00de4a1832d038a24f42e78741128e20e43b488b709a60a8c27187870f1a2c741408bdb189208340f8817d0922087c14e820b0fba00dc3fa85e30c4109b649d8287128a0a944a489430596250400b826d07fe251c45b832d038a0b3427882a3009e0ea424f896716e62c02166c789128d0a8e4a38769116e134c271820d05462f6a165c94710721da445b885d11ea)))) (q (q (ReplayFast.packedGroup 6 0x34e595814f130e034c0a6415f81ca30cc05484ab0fe62cac0af81d7029b053415f41139336331c089404d809a25020b9c86b10ba0f82099c86313e5044e089817b02650266181841d013105ae0b385e482571ecc23b4041996604ac66d80a9196618545fa812b17e2010466c407399d61e9430a81cf12b602a40394133998e32cc4ad818d04762542089ccb3061a266c659895b031a060c2bb40cd98ba023204fcc33149e066a049c945131e0d54389408f98960dda046c59112aa1d5c32a40838956020a023cc77198e318c4a1854b174e2c2429e8cc7076e011c113835081172e9c4a1854b0015020e1f581fe80df06940c2806e80e71fcc2558b2b00df057c0eb814d057d013e3208a0a802f071c3ec818e800f001c0278017128602344a04059890e0e141be404190160102019c39b038500ae4a48093011e22ec03740179282005c0158033128900ae00b893b022624f40b9401780b22f44027808302d625240038943128205bc27a80170712124c0478435060622ec08b808b1a5601cc03783e70266017401580db03b5016655d811315a224ec49e8a231282001c5d38b590452027c16380650c7a1b744a1854b06d62e440d68c3f17a215bc0e98945009e020c0b58189075e0894102894909ea34f400b838919661a0c51a85df18b6039418e83e718c62e8c63b80591a56266c5058837019a30cc63c893f168a19e40ff81ed035103364a2868d019901664a1816f05aa01642c18922810705ac4a0804f1292001c4a184f502de15ec10280171a560754003894302d625246958abb058e24ec089893d14462b44032863d0dba06244a08ba716b208a404f854b06d60ebc5c881ad187e0894027820502de13d469e801717a215bc0e98c7707122fd444c8cb310621a0c2ef87b317e2071c5d18c33106e19e463c8b2b1012057c1b8814d11d2020c0eb41d58bee0e242498435060601ac45d8bd1011601cc2698b4f00de0c7420984e1143609aa0b5c9491282013c49d81d502d624fc1ff80071286124c18187bf0faa1e8458c837300ba06ba0eac0071286044c49d893d128225140278205129213d400b849310620d2451a87930f221e3c292822310f623720b5c9450ab2154438083d880e3124c038409f80ca13ea003c007128a1b6c089893d12761d0447a8517009e1efc4a4801706da1e7c42e809f12ae1a4c4a0893f11de21c45dc849317c607541ce8413063a12c426686450385034e6a881d8800f25040698017000e2524027816b128907561ce81fc8257074c62d895b09560fac5fa8bf1199a0edc1d8880902be077c1b840d381a624ec089893d03a9034e4a08949000e013c279808b0416013c0458949060613cc20989c913060efc0508413002e0c7404589490606013c279893b022624f400389450e820674069812b0426018462382a709ae188c40985b109c60822105c03b10d634ac4a080170712044c49e893b17a22bac03942098ece201c3f04007800e252402784290912044c49e893b0a4628d457f830309e62bac00b831f04120df460a81c284131f5402a8221114a1e4458d41bd92822d640de41ff876220240af82bf03bf053410481de83ab25141968613028e05dc349847280e7044c49e893b18ee2e4455d82c714462b44032863d0dfa1e943eb8bdf146a331c6758cb31a7a2d640398615039e02a400d8bf113362fd463188b70f12307c3ce88a90f7a191c49f8b45037b07b426a41ab8f260b22045c04f117625242498303002e24ec2d0840b00ba15ca038c0570ae5001e4a08cb31276044c49e8945037a2bac5688abb14462f445a28237058e019431e8b910fae2f7c63b86150dfa089449f8741002e0e2469e81ed000e34ac0d5804f098212a425f894909260c0c2798113002e24ec18e841301a6024c288851b06fa0184436822f047e20c40458071077e0f2c29388030fee16220d5cceb146a331c0e780a900362fc45fa8b5909a9001e49d804f022624f44a281bd127e07b44a4849319662bac5688abb14462f445a28237058e019431e8b910fae2f7c63b86150dfa08941818017071234f455f8aff174a06ac4a48303009e13cc249843d02e22bfc089893d12761d0400b831d0826034c4de85110a360df40e1806103aa072c117852711fa1fe4318823304ce001c50d41ab99d628d466381cf1a5602a40ff8bf117ea2d645f3401b999a07fc0cd801b003e12ac60e8b2b034a053c0eb81aa83ff33340cd84ab165620240af82bf029a075c0ef89911832261a0fec9490926104c18184f30cda2bfc099c493063a27244c18132808333340cd84ab165608740af8371029a075c0ef8b290082261a0f9c2890bce31b416741f1849625120f7c94112b224d20efcd57041d07666ab8642829f35540a741d79aaa083a0e9cc6d0d35057e6ae815e831f1b440c741cf8a82063a0e6cc910f5d071e36887ae815702ac65e41c5856e1c220cac1ef127505e60bc8194838307644a0417382e625120dec1f3128906b613a8940833310a40ff4187830e25120bfc63f002d05f613789448173004405c417980ca0bfa0b5c42910a9044e4a4801714de2502077c79110621aec2d689a0813f1efc42e88f514e1026660b85d281072ca40bc834c809f2514027894b127623d43db87ff0c1e250c4a08083127e1cb404c893d04e6214c1fe868d1172) (q (ReplayFast.packedGroup 6 0x2dc5438a290a4a25244a0894311e217640b7802105f2049a028c07b0f5100264a0894302d62adc42e826300a2075c01988f5189221dc3b5896f128e120c003804903b20acc102838702b60fec1c08579094e12b426f8089105e00241f480fc80a3281c028894083af00cc42e88f5189205ac55b88770ed625bc4a38481090625144a181d9000e25040ad84a709be12b400382b3128608141c3838307f60e042bc88c703ad05ae47a885d000e31244a3804900660d643b5887706b619f40ec82b3128a250c102838702b60e0c1c28579094e12b427084df03b6250c42e88f5189200cc003894700920d6c1ac816b070e1dac43c83e903be07644a1885d11ea31240198007128e01241ad815b09be138425684a70cfa0e1c2bc82b3040a00244a041df87f62bbc028894083b7076c003815501b225020edc3fb1282231c0ebc0090bb2107c4ba4009870a0e0c4a188c7001220bc41f8a1a82d723d442e80071892251c024803306b21dac43c887706b607644a187bf02b612cc256816b128a23d400387910f1e224c29281d710621f7c2f7870883af0e1c02482b314920fec5778051128105ae1cc8387000e01241598b7914920fec5778051128103864a48aef131205ac2234047928e0e2463b8c631286152c584899b17e22e44506804717461a0c6274059804e147c52f403390ba23d46248947000e100441987bf128a00cc37286e30d76206a019c94910ba23d46248947000e100441987bf0066207c20f89bb127e25140c28943032e07641028409080e2504181849306f60164284815b09be231a019c0350f7e25140c2894311ea065c42e88ef040a31244a38007080220cc45c83d90d1a14c41318793016e0a14146894901c212cc4a2868d1756207c1b6872f0e42107c16a84af006503864a280350d1a1efc47a885d11de14c445c826312920a341478285016e0f643c981851286065c1028c49128e001c20088331756207c1b68ae3148e107c16a88450736038449e41d5806a24fc1ec87910f1e1494094800681c3038400c801d0ba500d601a894882b708141c3838103a900d60eb8945085200d40ad894710aa25020ecc04d000d075e4a280a3127e05444a041818a4a252a067c949118a234c0c084f30606033a051c0a3128907562bc82b3137e02f2051c0a31281060624481808147028c3ed894883a703f431880f2814707544a181d3000e0e7c051409b8566064c2cf809a83ab1efc0c241d3866a001a0e3c94305361d3413c41c58032007c01080bc836b21ac4f040e792962174073418591ea009c0c240d9917203620d6c0070112091405880910e6906a627084df0321066e3e5894a8323103c20d418f92961b1435e820717c6009c13c40e98caa2c240748616831b1e8c3254189842a25220c2c6db1381060e4a3856d086d05ee26f84e90df213720b0c0910489032e4a387890195039e4a5802701cd01e64a1854b174e2e444ac82e1116201e20adc7bf15a905664a586db004e1efc0c8414d956e001c1ec84b9036a24fa0a1c04d000d04a61598129038904764a38c63071220ac3d24105812230ea03cc02f00f103d619f888d0a5619aa013c0271559031e59981bf018e1282065c82d019503a618c85548197251c3b480ca81b324fc1598ab7097206ea005c00b03121a145c882e080db03d4524869c80d303142ea404380020af201ecb2f167d009e4a4802709262502013c8e1007a0f945f1894912160c0c003804d020a00f4013893f0566238406c804300d21e4c0438af700da20cc1ef881a80d303a4003893f00861e4c159858f137604741fa878501e201a40188374823b001c02182b3137601b2074c947063622ec4a040d9807a1e4c0038105127e0acc0a6894912160c0c46d88df11c22f8c06c84c3086610c40ac894708420c6c024808715ee206c4d58a5081b30a6c003804d0566252418184470286115c26783a5096605844a3831b11762502036c0fd00da00c41ba4027800e24fc159894902b6055408e84b1099a15d443680e901b2009c0df416193d6163c3a74159829a0a6c4a4830311b6238426589b507aa058201ec949020a24fc00382b3029a0c0c4708945007a107c20e841308ca24f44a3874103e22134024881912822cbc34982770f1e19840ac8260807b252418180d712822514003804d020a24fc159814d1292242c18188db11c22f8c0bd893d03e200f415083a506aa26d408e829b021a0f5408d8161180e297208ec213000e021c0ad84b101a100f64f38105127e2f8c485814d000e05ec49e874110e20acc4a48303023a056c13b803d10d904765f1814d12920c0c14d811d099621b44da805d0571047614d8447023a0df20bdc8bb000e252449c834b10da102c01b4105800e252418188df13ce25140c3893d127210740bd89411176017c082837282f725242498940829f20b40a740d581aa170a0a7c76917b2053a0acc06113ad053e533887e829b2524485830311c2001c5f1804d029a053c4f382b71755053649f82b302f60e7426784b3014e2b0c0ac814d078105ee18180a5130613640a6c41f009a0acc044881f08ca206441989470052053454a414f800e01344a4890b0606053c26784b3158605641e0841d127a27720a7c94912160c0c5f180a5083a24f44ee414d829a1f54052414d89662b0c0ac87d50781) (ReplayFast.packedGroup 6 0x268c20282c9128e0f8c1f3838106f2018401e8361021e251c05c867d0096012447688e3127d02064a383810cce19f45268820807b249c01e894880db094c1be83810236251c60f840500da2124172893c80db0e744c0402d8046009c3e087c30f7a1ecc1aa84f705ee01542eb88a702362442007c00f13862522007c0270f26252417c800f12920be427a879300461f0c3d98055130227b458c806d005a29aa007c3e5001e004c0408947063a0b2458c8849127224f2007c00f129221b4061831b018d003e0078321018f251c040cc1f07da0fd44b3809d0101030e4a484f502da111205cc92712920be4352406d8236041a01ac5331281009e09380b9005203d405c812702b205f409480290186001c05c812702b205f406e8947009204a4200831d005225240cd83c507fa2d445f187f90ffa081c013803508260c0c3fd86bb03ba270c1e488a701ae0df450485db121a0b5403680c50c39030e06387910f1e205c2cd80c2818f252427c8303000e03744a38049005205ac4e180e702ce055425080c701b62cbc06988a881eb24fc346816b117220ec3c7881701ea030a073c41306060c7406b84f908020a6c0e18089012e0fc416e80af01f9037600381330d2a07c401489410f12092449f8a0110ca1a4c3c580e71292044445b897301ba00a43c48249127e06c42c2893c81bb0c4427c89490606050c09d816f022e064400f80dd09c6053c4a54191838e080418a417d81720564088817d127e25240938129033a04cc34986950f1622dc09d80b90322270c0d082f90042008c00e838110b216541f48b030856252a0d0c1db071a06820edc94905f21654202419d929202e44e1889d128d064601487910f1e205c2cd80c282fb00a409380b902d61e443c78817033a030a094c127000e0adc09482b302fa00d449f86bb02d505660ac8942824f02e4051893f02a2250205cc0b9128103664a080b981b202e449f868d03221e443c7818116a1036605c8151127d02e601980d9128d00ce003804912820acc0198b51004e00d435d881b0a16250c05c80290b360ff40c789490d5e124c0b7830300e2049c4b8876b0ec2076c1aa892683eb24fc159815314fd04de09b85eb01e107c634682b3127d07a6357894283cf20cc200812a830f2ae40c341b9856607a43264003935a000a0bdc2571819011649f819305660814028804502f6138c4358a8b0372230461741df800e032404041db906620b41ab8947136e0d62023c04d008d00263a080088137026c49f41d78d2e001a0eac421000d067647a894a830720c40c1417982f225020cbc80d0051022e49580068017002c045414d96b2050c5c88342809b013400340d3829a252a001c00301a50626001818882bf000c0af404180060102039c00300e5064610d894a8107000c041401b8006006a037c00300dd0616001819c82fb05f44a5416b87b2252a0adc00309b5055e00185068277163c4a5413391ca252a084c00309a503e60018b8081eb23d44a540e180062d8a06ccac11295032e0018718817329544a54059945e252a028c0030a590116001813a807b000c25a403b800600ea01ac6e5129500ce3df894a805321744a540278dc6252a004c2d5177e2502002c007163a2872001c00700060acc0ea8944800700d442e87bf11ea001400180090cba009c35d89450dca1d2416a88b90d1a02dc5d580591286065c00381d902ae00a450887931282160c4a48ca1146e05bc49180a1083e189407c85a70b5212c402281f6804f00d442e87bf11ea001400183d9128900164a388b70195000e628894900061dac0028793127e00cc05c803d000e0764159800902ae1efc47a885d11de009c4a1820514221cfc043895d12820914258866103ed00f600287930f7e23d442e803311de001c0ec893f056600240ab8027128601240db81bf090612044a082b302ae0814508885b03ce0e0417b81a3161e283c0d48ae0800700143c987bf11ea217401988ef007a001c0ec893f056600240ab802712860814508804912920144106887f000620cc06c87bf11ea217401988ef004e250c25886af128103660ad82510be20d6c12c825d0906120406c819110b10366181819101ad000e00381d90012055c0138943040a28445f188f50f7e25b450b87e7047a09fc258829d00060382028c0070012055c06c8940800b00d442e8007127e00240ab8005165e22a406c8940800b00d400387bf11ea217401988ef007a076449f82b30012055c0138943040a28445f1804914c206fc45488af128207d40f4885b000a01443b58009000e076415981571282250c4a4836f02de111421f8431096225745768297064225ba028c971041a0a141468aef01e900f601a800703b224fc159800902ae009c4a18205142223d442e87890b1e2cd445b8769007a090411e89410576236425881f6806700240fc8207006a001c49f804903b20acc0ab88f510ba00cc4a18a11128a1b9435d894101b222a44578b2f06aa077415d81bf0ec20c144a4885b12e205bc53a844280671efc0c28944801300243df818512890026019803510ba23d462487bf000e250c1028945026625043df80090f26217447a8c49128e250c0888b79000e01240198321129204241ff893d06362494447807707ca0142099c93f117211541ec868d0266098c3b587930f22))) (q (q (ReplayFast.packedGroup 6 0x25045ac82d71a5631743eb81ed01ce16441b588c300c603644a080e70e822b4463b8ceb000e02244808021003e263c2e48abd046e266c44c80ed01520294419813701e200f4659862100fe02bc6638bf1083e0f04029801a814b0364675812b198e34f40f0801a80c7269c55981dd106620c402a8063060a03c403f80af078102560148095129102660a489a6812b251c537894080b300a44a380d9127a03ac02c87c30106252202cc02900b1020e20e896a80b3252400382b30112251c024893d01b6206c4cb8940802300a44a38949010600a4435894900b21704150886105ae251c00382b301b213cc04480490042007c00880d907fe2502008c31b014a025407580db0132107451d881b01de004439b40a592920c0c430802910d6016416b85c1128e001c15980d909e6217c0448049016208144a1874118060292058c029000e251c4a4886110d6016416b85c10566036427980890092008400c800901660c0c3ce8a350faa263c07780b1128502ce4a4830310c20b5c2e080d909e6217c05280e7128102c61ed809705b902960038ab90b92029403f8131015e2d1c31040a581e20db4419889f10350166003804d056603642798089053e1e44164841f00b224f4424830312d60414012840b01c227da02cc947000e013415987910592107c14f80d90112012404a893901d6036c51d881b0422054c3e181ac8053252401480d3105a1e2402c80a50b82285440e890f0f86107c4b540a580521e2445b8115105a034c0c589a68053252445b80b10052166c0c5878100b21e1c0c0830308260e841af80a480b322dc014818b0b3604544a08059031d02c6059839d1292104c2c2896a8123024405880df873a13cc1818413079502ce003893d012a047c20a80c50166250205bc49f03be0a5a045c947009a081459381530222252427a82c505660224024801f0b3203cc078842d011604b409783a7007602dc28d827b0902037c1ad8135027a1a92083c0070112079c010801f115a04dc1a440f5840a0712075c00700920acc019840100d1008e1d18011002a001c63b811d128e0e240248c63172200740118b8f05e6003c1778381168221b45d286671926101c2048d3b17f212045878cb304d230fc0754093800e1e3c3c883f715722924049821681db226400b40eb93362fc430a815e81cf250c10284f704f103960bf853881c7073c3ec80e4816f277c05b40dd83c6251a06bc9470f120862069c7c1183d020e49e8a6f128100ce019805f128100ce06e8cb307ae0acc044811f006607640698035174a2e44569895905c2221406b878f12861e4455c87b3183e31dc08e8c630092036c40f8403139633ac04a811902962f44076836d0e922f7c4a08b59114a2d1411b8b1f03da06f43bb81f3061a013c4d68017013e34f404140dd8566022408f80d3006a035c3c789430f222ae43d9804901b6207c337894f0d2625041b6805f012a052a06dc833106219ba06bc7b316f2243c4198a9481a728d40f38a94817b0fec04483870702034c49e8143056600cc0448049146a079c0958137152a22b44a18205017a129441740d3927a012415981e903ce04ac09b88ac818f2b2c2d780e2818724fc0aa8c8a817320b43c4803e816f139401d408192862e9c52d4079870e32da036c68d0e2621242a786d7126d018e48788330079011e597868d037d00fe20f881c807b24f40038849115a04dc3e6402d91722d5c0d989cf0f261c32007c941007e0bdc01e802d0f12251c1c0878f0f22003c659802103a20dec60e806d083a2b444a3806319d6009c695893f03da14cc5a28c77023a2e3c1848061008e0af43498472808f00bc6318c7703b2152c5c88ba700f215ac58f8c5b008e2d6462e404781ca02a45d38c6318ee07645c88bf9187e266c5f8804680db15144a4403f807a00b43c4894707021e3c3c8800f004e1a3445c803f10d61abc4a0403f816e26c401f809d1282017417a403f804e0bdc4a3838111721a3405b86d5127a26c4507808111721a3405b8941004e251c01f84f700d902064a0805d09ee251c1c08205129222ec0d7806d02de102c0438203022e32d4084847315f611443338141118d011e04f84ab00de2f44023406d929205bc2258116807f138426f83811362018458782f7141e068c2ca84f7040a06a456b82af12822b1409c88c702f6072c12a403d805a1e244a38381001e009c10288a1112a00f43e187b309ee0bdc0ab84e3007e05444a0403f928e24fc23e80490cb6199c1e1876b05de027443b873f088100f6013802d0f12251c44a88a10702003c102803d02a2250201ec93f014611f44238667103e1dac526846308ce11a448a8b71139d00b60078027005a00f4016800f004e00fc3e187b300aa033a01fcc1f014624fc0a88940807b251c1c0803d128e0e043e187b309ee01540d1810d08b6199a01ec03d127e05444a0403d8146211c40d402d805a270c4a4402d801e00b4013803d0d1a07c44a0893f165e00fc202841f05ee01b201fc93f128e0e0402480810902120c01f893f03b2081407582ef149a042c03682c9104a01741f48417081a20c40ae8ad7052e054c12184df0a9900fe4b788330802206a01ec027040a0bdc03680b9083e268c15084050592251c1f183e7070200f4333867d05de043c01f82e7052d02e6102806d083e) (ReplayFast.packedGroup 6 0x124159801102aa06ec0008791124e2bfa000c93f001a001c15980c316e60004008800908e62ae449e805f000e24fc15980c310e20b5417581651291003e1fd8013002a007400c8c1d00421e24333896f0902120c200840719d6003c5d2856b034626c4587841d00ba09a4568829706d631740114021804e0034008831b00320b2418d8007066a0d8c24f8297124e0bb200fc00b07f600444d8401b80c2017402f8043052d006617782c302150056330829a8027107c03c89fa802325242498940801b00344a084931291003600d893f000e0044200802703b2021c02480c9056603f41628015001a004c05b80a1063a084c004800b00321d0408181d3003e001c200893f009203f4050831d0e82040c0e986231412252200fc41313ca188c40a80611282229c00b869e80330c7449e841901fe040400c808f09be034200dc0070022032418e8401010e0a84004868d02ea2ad44a481950036001c00880c90012009c3468ab5010e10040ba819501ee05741508949117200540068013016e002c3c787910d7611cc54f865d128224f415d86b100be28fc32981010381006e47188a714120b6200cc31d0832075c09183770a36286a008c027000e004449c893c80230024008893f129222e43468027000e021c009800d00162ad400c8027002224fc3468009054222e400587930f1e1e4435d8a9f1572170432e85430576250413181710035006616481150332229c20f88490576102c279830315ee00dc00c85730062193a00dc94909e6198457781168023009c00382a10092004449e801f00421e3c00d82c91066107c424888f00ee01ec3d489488043007c55e802703b22e440088ad112b20b84004893d0e82001c15980871a5601241508013001a0e2463b800b06aa008435d8299114e0b2415d841f1092331c2058bd10a72252427983030f522bdc2b98b19014203ec0308031174a32cc4768623183a069c35487a312a22d14442802f17be1bf42b580e91a7a01ca010c2a106aa002449e814708e5007e0048011127a0a84418801b06aa25241818019028e11ca00cc2a11062006c1aa80090d760a644c288a700320aec0308572803705dc04c4019800e23b42f983388023001c49c8026801325044a4800b00320fec00489430022015c249830300e206ac4d84019804e07644a18205000e09640b1894909ea124c51b824d1176045c181809d063603542268453141e02ea00bc0070d1a07c449f8b2f0185002618e894900120e1c4a0805709260c0c4bb40099286009c4a484f5000e08140078035002215e40048167049a02844a08949027e19fc01540118016001c007829a8017009c4a4800b002e251c3b48011127e22e43468007030620b43c48649086e0454513804b083e006c424893d006a031400c8a5280370e744b54019956a250a00bc947002224fc34680d3105a1e2406e400b8016039c4a0400b80222d0c522893f003201345c882e1001620c455e82390fae001c4168c63105627d41c4801b19d60f5c695890117a2007c0368bdf15a600d44e88c7700ce2e9458f899b0c2e226400b856f01522e8c055809f095601bc65989ac8017004449f8019009a1a340058007156a00940448175003e031c3d9890f0256196440f87930f2224f455c841f1282047c060805f12d20db42498085181e0b540a580b502c1006e5648a330032004449f868d06721cbc390801b002224fc45c868d0e860db436c86d70d7622ac14982c88037128c00d801f802224fc026800b004a25ac0418055127a1e3c3c8818680371ecc257881e803300644a1801f002224fc00c89430d1a2ad420980190016250c4de8007003625aa00fc01102ea24fa00dc3f7018d00660038035002224fc10280070112002c1fb84f508021a340108019001214e400d859c8017002c2798011127e22e434680210032081400f893d00122504073816f06da153c65689cc803f002c12d8205012e13cc02d89408017002c53789408017004449f801f005201345c88ceb198e2d0c5228ba50016250c1eb8d2b12022634568802f0c7a180c63b83890ad632cc1b583af13a205a45e8817516122af430b856f1a7a0102014c4f3073a260a00fc943003e29bc4a0401f803e03e4219843103a9007e49e8011127e1ecc036401b80fe02bc06f4011804e00a44a3800700220124159840100d224f44a4801b002200a44a3800708020acc024801f1566250415080e70126061200fc011012213cc00d881710221e443c78029128e001c02682b308260e7420084731286025c07a82051316093c26f85890bde022a00dc941000e00a44a38011056601240738413073a001c4a3840100d2041c4b589488023036402c80110256006c0168059007a03643c78791003e11ca016c9c712d6252200fc0e71281006e06c801b00b200f402a87910f1e11ca00dc0e71281004601e8029009a2e4404a8ad112b20b84003894718c620ac02c838918ee1e9400882b301b233ac044804912022634010801f106620c44fa813701e22af40568bd11136019405382450fae34ac2718cb317be00b44618b4518b60eb40e681790152266c5f8801b01b222b407389408037331c69e801a807b00a40268b91012a2b444ac82e1000e251c631882b00b20e2463b87a500220acc06c808907ae0124010801f0d1a1a4c34a8b4505c6)) (q (ReplayFast.packedGroup 5 0x64c23e84410006143c28c895f0f26271424687911142229444a878f04c625241818869141e24f422784730b96250a005c789128d00264a2800102a22502001c007128a00044a081d917222f440a88627127e0b8c00b8947105a000c004808115a2067c49c800b0b2e17d40a988b708222e940dc86390319000e00b89470ed200144168007128a25040008151127e0acc31381fb116e1e2405c804b0e0e000c0cf89390016165c10881530e0a215c0658b71002a06fc0e4847b08c2137c01c88d109320e42001c017128e20b43c48769116e251400089c7032e000c4e784e302b62522001c00519d607644a089450002054449f81ed19662f44171801718c224f463b8b91029a1f5c5ef8b59168a2b4462e800d0956251c3c4882d10361ef43e08355138e34ac37e849b061a038c05488b70c72001c3b481fb00960acc31381bf037200440db81eb17ae250c5d2847b08ba06943a087a317f200ec072856f09ce13cc2778abd009e2b9469d8c3d0005005e4a289410002054449f86271116252200ac94110d60622009c94708fa05440078947063e02fa008c06b0ed201442708007127e0acc02281bf081e01f2007c93f10b6026a006cb1f17221644046822d0225002e24680071272017c20e86b9024a0bf41b9400996b207bc49f8b45001100164a28005000100264a08b5903da0332002c941128a028c0a8893e8003009c00089470f1222dc4a48005001200140038001128e22dc3c484b700960acc0aa800b008e07944a0400b804e00140008947116e1e244a48c89036a0aec57f4009927e1a340cc8c8905762bfa002c001128e22dc3c48949105a1da406b800b000a05143248c21127e0aec004893d1282001c1d98a1f00be01d42f283748013009c0008947105a22dc00289490f121a540da81451842035c0058585138e250415d894909e60ecc181805506ea015c01b4005800e00044a388b70f1212dc02581151292035c013800b144e0b5c20f8c1f001221241d9830309e60e741df80a1128200ac24988bb03a2250c1ba89a507ea259c4dd83f30e8201841508213010e05cc311800503a500264a08949092600044a380d70f1222dc08a8a2705ae24f400482a1183e0cf40134009883e22dc08a800b0aba0c1402f8120800325044a4800d00021a340088027001600240cc805515fe248a004c7910f1e0004004818714de24f2006c027001a22ec18d400180220034004800b00021a4c34a8017001e24fc01383ff1291003e18d80130036007a000c93f004e00041ff89488003009c0ec80071a5605345c882e30fae24fc0f68b4516b20044006800b0636003c0138007127e) (ReplayFast.packedGroup 3 0x128a009c00480010f12251a000c0090f121e4c005800712822514002800102a224fc24680030066004a005c005128a25040008151127e189c00187b3127a28d423b893b108e0acc06180bc801325144a08005000212340018009000a000c20e8af51279002657a893d00be0cbc0048005128a00040018af5127a25040a887b316f224ec0fa86908013251c416890e8007002c02a89450002000c0ec8009001a250449f800708fa0c7c24681a3001e00944b58948801b002c00289450002000c4a3882d007e11bc4e380ce80170024003893f001601244a280011282))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008204000000040000400000000000010009080000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008204000000040000400000000000010009080000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008204000000040000400000000000010009080000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 79, 84, 87, 100, 154, 174, 206, 213, 219, 229, 230, 235, 250] 0x400086008204000000040000400000000000010009080000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
