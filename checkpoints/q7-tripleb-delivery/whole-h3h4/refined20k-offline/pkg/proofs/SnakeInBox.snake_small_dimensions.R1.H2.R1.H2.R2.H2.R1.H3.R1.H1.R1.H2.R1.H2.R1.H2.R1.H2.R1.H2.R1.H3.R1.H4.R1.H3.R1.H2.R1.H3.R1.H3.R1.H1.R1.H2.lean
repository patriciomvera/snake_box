import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1b435865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeadce252)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738e3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x138840)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xea1941a825)) (.fork (leaf 0x1021e43a869) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x122894)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x140850)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x7506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12e8ac)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc157b2f4)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac32863)) (.fork (leaf 0x11518d) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110e1a268)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b3364)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x144681286)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfe1bc3584f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf25dd256)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb8569236)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x124e42274)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0xba15426845)) (.fork (leaf 0x15224444809) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x133836)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x124898)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13e675282)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfa1d432835) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xffdf825e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x133e6027c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c5d89b)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x115623444)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe3dc037e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14968b514)) (leaf 0x1ee3d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1b43282d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xee5d53a8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb4561234)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1398c2)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x720dc1a833)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10960b264)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x123896)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13b66f4dc)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d439855) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13065927a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17e2bc4f88f)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11361f26a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe0dba24c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x146685508)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12d82a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128649276)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c2884f)) (.fork (leaf 0x19623c45883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10de14426)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdb5af24a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14167b4f4)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xee15c1b817)) (.fork (leaf 0xfe1dc39857) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x136e6627e)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e2ec5b8b3)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x118e2a26c)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xe75c738c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14ce92522)) (leaf 0x1f63cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xecdd2254)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb255d2b8)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11ee36270)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x102a03) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106e06262)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd1d9c336)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a66d4d8)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2402803004003004)) (.fork (leaf 0xf21d439865) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xfbdf025c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc357f23c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e440879)) (.fork (leaf 0x19e2bc4888f) (leaf 0x2bd))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x145683504)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x108a0f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf45e1258)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba56d236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x126645274)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xa213c2684b)) (.fork (leaf 0x1922a444809) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ce12422)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x142854)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea1d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1308b0)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xca58d240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x134e6227c)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2ec568ab)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762726c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe5dc4250)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14be9028a)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21bc3582f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf05d9256)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb6565234)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122e3e272)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x14624c41803) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10a60d264)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xd5da4246)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1418d2)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x12222408809)) (.fork (leaf 0x1ea1d439865) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfedf625e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13e8cc)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c4f897)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x114621440)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe2dbe24e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x148689510)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5b036)) (.fork (leaf 0x1e61cc31833) (leaf 0x160eba296))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf85e925a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbf57723a)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a64d276)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2744688b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1348b8)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdc5b1360)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14267d4f8)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1422741081d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e00260)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xce595242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e6827e)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c678cb)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1298a2)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4798d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x1478de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a824)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb155b2b4)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11de34270)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04406)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd159b244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x139e6c280)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14c868))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfb5ef25c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e88c)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xde1ac33863)) (.fork (leaf 0x15e27c4888f) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11161b268)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdedb624c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144e82502)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 24 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3ec798db)) (.fork (leaf 0xde1ac2782f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12c8a8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb956b236)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x125643484)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xea1942a845)) (.fork (leaf 0x15226444809) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10c611266)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd85a9248)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13f677282)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xda1341680d)) (.fork (leaf 0xea1942a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1005f93f0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x120890)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13466127c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c5b8a7)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x102151) (leaf 0x1368bc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x128820)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x149e8c516)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xe21bc35867) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12b826)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb5563234)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121e3c272)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14622c41803) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x109e0c264)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd4da2246)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13be704de)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14620c11803)) (.fork (leaf 0xea1cc32855) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f8ae)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13165b27a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x113e2043e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12781e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1448d8)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5602c)) (.fork (leaf 0x1e61d439863) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf75e725a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11d80a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12964b276)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba16c2a853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10e615428)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xdbdb035e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x141e7c4f6)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xba16c0e81b)) (.fork (leaf 0xee1cc33837) (leaf 0x150870))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff260)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcd593242)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13766727e)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de39c678c7)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xe7dc838e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14d693524)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeddd4254)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb355f2bc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11fe38270)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622b41882d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1328b4)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd2d9e33a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d439835) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfc5f13e0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc3d802fe)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12f65727a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023fc4087f)) (.fork (leaf 0x19e27c4788b) (leaf 0x63e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x145e84506)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 21 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x5)) (.fork (leaf 0x1021c437851) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf55e3258)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbc5712e0)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b846)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x13623445883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10d613424)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x140e7a284)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13a2540e815)) (.fork (leaf 0xf21dc39837) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd260)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcb58f240)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13f84e)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1722dc5a8b3)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x117e2826c)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe65c5388)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14c691520)) (leaf 0x1f63cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf15db256)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11b806)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13a844)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x18628c41803) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ae0e264)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd65a5348)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13de74282)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15222414809)) (.fork (leaf 0xf21d432835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xff5f725e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13365f27c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x17a2ec4e89b)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x114e22442)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe35bf24e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x148e8a512)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x6604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf95eb25a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xc05792f0)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13c8c8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x20238440861)) (.fork (leaf 0x15a2744680d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110619268)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdcdb2362)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x131832)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcf597242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13866927e)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11be3026e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe9dcc252)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14fe9828c)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 16 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xda1ac3284d) (leaf 0x14785e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb0d5a2b2)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1388c0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1021e43a839) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04262)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd0d9a244)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x79072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfadee25c)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x11e80c)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12ce52278)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2444788b) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110e1a432)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12681c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x144e82286)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12c828)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xb8d6a236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x125643274)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xda19426845)) (.fork (leaf 0x19224444809) (leaf 0x15587a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1338b6)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd7da8248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13ee76282)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xba1340e80d)) (.fork (leaf 0xfa1d42a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xffdf83ee)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x120810)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x133e604be)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de39c578a7)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x13683c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe45c124e)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x149e8c288)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 2 4 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xda1942682d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeedd63aa)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb4d62234)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12163b272)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x12622c41803) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b414)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd45a1246)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13be70280)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d439835) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12f82e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x130e5a27a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c4f88f)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x113e2026a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe0dba372)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x144858)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x87)) (.fork (leaf 0x1e61dc3a873) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12d8aa)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xbdd742e6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128e4a276)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1962ac45883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10e615266)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd219431845) (leaf 0x141e7c284)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xee1cc33857) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe3fa)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x121892)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e664ca)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc5d8b3)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13783e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe7dc8250)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14d69328a)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1b43582d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xed5d3254)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb2d5e2ba)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11f637270)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1021f42e83d) (leaf 0x152874))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x107607262)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd259d338)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13ae6e280)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d439855) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfbdf03de)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f2fc)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13d8ca)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023f44087d)) (.fork (leaf 0x15e27c4788b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x145e84286)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c437869) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf4de2258)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbbd702de)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x126e46274)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xba16c2684b)) (.fork (leaf 0x11e23445883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10d613266)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1428d4)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xba1540e815)) (.fork (leaf 0xf21dc39857) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x101dfc260)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcad8e240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17e2ec578ab)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11762744c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5250)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14c69128a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x149862))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf0dda256)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb6d66234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12363f272)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722d41c835)) (.fork (leaf 0x18624c41803) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d418)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xd5da4346)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13d673282)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1322240c809)) (.fork (leaf 0xea1cc2a835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf63ea)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x132e5e27c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x14227c4e89b)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x114e2226a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe2dbe37a)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x148e8a288)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10613f) (leaf 0xf8dea25a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbfd782ee)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13c848)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2744888d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10fe18268)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdcdb224a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xea19431825) (leaf 0x142e7e284)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0d416825)) (.fork (leaf 0xee19c2b837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e003fe)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xced96242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e684ce)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b62f26e)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xe95cb252)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14f69728c)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 27 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 16 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da1b435865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12a8a4)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb1d5c2b6)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11e635270)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106605262)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd1d9c244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a66d280)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfb5ef3dc)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12de54278)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023c440871)) (.fork (leaf 0x19e27c4888f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x145683286)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf3de0258)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb9d6c236)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x125e44274)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbe15c27847)) (.fork (leaf 0x19226444809) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ce12266)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13f6774ec)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x130830)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc9d8c240)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622bc568ab)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x116e2626c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1288a0)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1458da)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 40 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12b8a6)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb5d64234)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12263d272)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x18622c41803) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c416)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd55a3246)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x141852)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x18620c21803)) (.fork (leaf 0xea1cc32835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfe5f525e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13e84c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f897)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11462126a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe25bd24e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x148689288)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5702e)) (.fork (leaf 0x1e61dc39863) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf7de825a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11d88a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129e4c276)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2444688b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x134838)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdc5b124a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14267d284)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a26c0e81b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff3fc)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xcdd94242)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1376674cc)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x129822)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14685c)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43284d) (leaf 0x148860))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee5d5254)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11a804)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x139842)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021fc3783f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x108e0a264)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x123816)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13b66f280)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d439865) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfcdf225c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12fe5827a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17a2b44e88d)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1358ba)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe05b9370)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x146685286)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x85)) (.fork (leaf 0x1021c437831) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf5de4258)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbcd722e2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b8c6)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xde1ac2784b)) (.fork (leaf 0x15623c45883) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10de14266)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12589a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b284)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xea1541a815)) (.fork (leaf 0xf21dc2b837) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcbd9031e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13666527e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc5a8b3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11862926c)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe6dc6250)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14ce9228a)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0xde1ac3382f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf1ddc256)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb7d68236)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a8c4)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x20230440841)) (.fork (leaf 0x13224444809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e41a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x124818)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13de744e6)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19222424809)) (.fork (leaf 0xfa1d432855) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca15424845) (leaf 0xff5f73ec)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13365f4bc)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x17e2ec4f89b)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11562326a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe3dc024e)) (leaf 0x1161ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14968b288)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x6a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e82c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc0d7a2f2)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12be50278)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd219c32863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110619430)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdd5b324a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1438d6)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15a29416825)) (.fork (leaf 0x106a0b) (leaf 0x151872))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1318b2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x122814)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1386694d0)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11c63126e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea5cd252)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x15069928c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193a27fc72909fd14762b588db0ad9146e35685290ad5146631e863b04e5145e45c83608a0b061410044ff8e4e09ca0a7c14f106d13ce2fb88e70bf113c62a888db0a9d082e351820a89df210c0b884ee896312c441f44ef88ae110a276c8390c6e206432744eb8e5609ca243c2b3090d139e1ce83a30776210a272c28304fa09c2256c28f0959138e41c881b0c9d138614886310b42166a26fc80d0ff513762d8827289b720dc2d785f6841705ac10544d986820cf413a44d7801220943e88815105513564218807102612fa260c6fb11ea1bfa25fc843100223fc3fe44b38f5e1ec413944af8e9a12ba183c37906c20c16182830704e112c61268741095f1d4413b44ad850e09c2255c8370c02238c2fd44a991361932253c47708751296389871704e5128e181830104e1093641f873d049a1d02250c2f305de09c224fc2890761127617b82f504e1126e16482cf04e9126665e8ccc866b0cd458d4497866a2c6224ac335162d124e19a8b14891f0cd458942b9857228ba245c2b91459122615c8a2a890b0ae451444838572289a171c2e3144112061718a1e88e30b8c50e445385c6286a222c2e314310c261848a02887f0c245004433861227fa218c30913f910be18489fa885b002c4f9442b866e26a2214c337134d104619b89a488170cdc4d143f381ea261a193c32712ed0f76193897486530ca44b443578652259a172c95906ae0b944a543db86ae251a1e8c80d0a0619321ddc8170d9a1eca1dbc28107ed0ec61b8836087270bf413843918b5217fa02ac05504e10dce59686cf165d0cd6587800116210c960a28836805320f4154802905610c8e4bf898100e71414039883e80fb145c03e8838861327dc14889f885c7285450b80db8b6a20dc06d85b710710b1e502887f140d0b165188a330213042408b88350b9e20da15cca230532289207bc9e713ca21e44e1400b801627544f1400b86e603dc19b89ab0616267419a898d064e25f416382c505c60c2419182b90016332c664890c8017002c48d42b9857224a2191c32312650c26184894085c70b8c4a842c5858a2582163c32512dd03de19b830b01ea0c9c19489bf138226bc4d48999133626444c4897712d20e4417282c71292252c4a2893901ee24da1c8c9590aca25521b9c337061603d44e889d313860d9c4dd89a91336261c4bf886d13010d9e4e189ad10ee26ba1abc357126a09e449b4357858e24e219bc99f052e2682185c0f5066a262a07ac33706ae0c2c17282c712b625744aa89491296251449c80f5126d0d5e194896a866f0c9c4bc4335866a0ca4192896c866b0c9c4bd432992c6000c4b2432792e209ec4b94325858a0c2c4af42c585c60b144a742e386120b8c49f430986460c24498432386460c946648cc712150c96005891886470ae4493430b858a0b944a642c585c60b1449e42e386120b8c497430986120c2c6638cc512110c2e005891686130ae449242e5858a0b1c49d42c585c60b1449642e385c60b946628cc3120d0b96005891485c70ae449142c7858a24ac16382e3198232fc48142e380162442163c2b9123d0b1616282c71986330448242c78016244a162c921057320c448e400b905a243a004c009119a002a15ac0091196002a159c0091192002a153c009118e002a150c009117a002a003c009113e002a002c00510be001a14cc00510ba001a14bc00510b6001a001c00510b2001a000c00110ae000a148c00110aa000a13dc00110a6000a13cc00110a2000a13bc833105e212a13ac831105a2122139c82f1066211a138c82d10622112137c7dd001509b6371800684cb1b8400342538dbe001a127c6dd000d093636d800684971b6400342498dae001a123c6d5000d0916369800684871b4400342418d7e000a11fc6bd000508f635d8002846f171400342298b86001a112c5c1000d08862df8006843f16f400341f78b76001a0eec5b9000d07662cc8002838b165400141a78b26000a0cac51f000d064e28e80068323146c003418f8a32001a0b1c4f300050576278800282af13b4001415389d6000a0a6c4e7000d052e2728006828f138c003414389c2001a09cc4df000d04d626e80068267136c003412389b2001a08dc4d7000d043626a800681ff12bc00140f7895a000a07ac4ab000503ce00384a9000903c600384a7000903be00384a5000903b600384a3000903ae00384a1000903a6003849f0009039e001849d00010396001849b0001038e00184990001038600184970001034e0018495000103062478008817b122c00440bb890a002205cc483001102de2178008815710b400440a987260022053c27b0009029613c8004814709d400240a184e60012046c26d0009022e12680008113092c000408784920002042c2470001020e11f8008810308f4004407f81e20012036c0ef00090176076800480b70394002405981c6001202bc0e10009015605e800080a70234002405181160012027c08900090136043800480930214002404381020012020c07f000900f602b80008053014c002402780a20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d0e3a1883e8e7f1cfc41f44d78f3a135a06ec0db106203723d6c00104a11d063a0883e89d3000c27442a185421eb23f8c291017d0c36186883e86230c4441f4313862620fa18bc317107d0c5618a883e8b8f0a642e347ef84f6017a154c2a9107900ae13c802a825f04bc41a47ed825220d2092c12510691fa60958834825b04b441a43f587ea21021f7c3ef10811f9e1f888408b370a442cd41c7838e20e20e4c1c91071072e0e588388fc70ac441e42af855e20f2155c2ab10791f761fb88408fb31ff442147cf9002210a3d7c7f910851eae40188428f531ffc42144f58ff6210a21ec43d1085124613d84f488670024248432988660ca44f789e50b02279a194c9d506511e865e9868717a9049e09388348f2b210c40c86370dc51e4634b85030aa91e3e41b80d502a2053a3c3c82906bd1836533860d14d11e0e17384d906311dde1d082708ecb00242484391906e18141c84763906e12ac0ee860904ed1d763ae8763109d1d5e3ab895686530ca44ee456d8ada32423adc56d191d0c8e19189828e6b1cd44c946d583a6074441e827504ba1b5415845f98bf220da398c09b02ee1cc23acc1ad110206c23a9cb8105a22e0a398c27b05e61cc232ecab70cba2ae235bcbd30ea62f52329caf504662bca327cac5158e2adc55c8aab113a2a8a2aec75f109d152e3278838855b0ab441e4549907a0ac443182ac860b0c1422344e3883e0fb225ac83f09b210fe41f82e706e20c5a1b2c36511560d7a1f6c3f5115a0fb2216c26108ca0f02214c47b0e790fce083821304110d9e41c851509c508ce11986b710710d4628a856a866f20dc2d985f68617041c101430986a21d4c41f42e384f212d2163c8390b56196432942b98a9620e207ac33f06762132005c2c7087e0ae4171832714260c2421483f3001603d4185833713e627d41b3842d135e279c2a48980885b261c4cd842d135e279c2ae8990885b26a44cb89a7137a27344ea89de87e70fcc4db842d01ee2722214c42d01ee10a44e689e1001627d221fc2c514790b1e5288a4f087e28fc1638a40887f0c9c5078481091610461628a3a864f10fc208832913c20c9c21489ce882327c419489d513b90ca619389cb13920d9c17289b2864f0b941f989b885cb10443ac875b064e0ca43ab82e48eb70c8c4c247598e6a26523abc95309a625523a7cb01000e2c0a3a6cb3b000a2cf23a5c83d16920a345a5474798061e9c602440798c2101c631456d8ada323422c8c8a8adb15b44214745995a0ad4657442b996a002465b442987e626f42158735061626621f9c4290e8a0c8c1f947458e6a265a39ec1c310711cee41c85b30d5219520f6cab703da2ae239ac98f00fa2642399c8390b661aa4276473180d2017a0a4c4b90aa1051641b814500b20522397c29704e90a4e134829304a11c9e2d485fc8e330004142825704a11c5e3e587bc8ccb0dec1b886650aa91c4e62283e3188d1c3629384b909691c2e39084fb09e91c262b085548e0b1494293827285bf0b7c41e46ff848e090c378414d906e17ec0ee814d04ed1bc641f86ef11fa1d0a377c73b107d077641b85f703ba17ea170c2e105ae09d22d6c8370d6616b42fb405b9072016c03c82748dcb2f4c5ea83430eca20fa371c8430ff223f4400439385f20e4a0e6c1cd10710ede420841d076d110622088428dc315bc0c886df8af609da36ac83d039e07440ea827505a61b5442646dd82da05bc13840a5907a0ac401483c90782029402e8274811b023413a46db87fa102442646d990de06ba36bc1d1019206c236ac83d07fa0b5415846d382de017a368c405073e0f0235fc091012a09c235ec3af075a09c20c8c56f032215aa35dc73d107d1ae622a839d088d016e0e181c900b61ac60e982748d4b1d843b382768d3706ac43481ae880f101c42045f78bee20da348c84107ea22bc1f7456988ee15a2310c3a307dd187630e8621109d13ae39684ea8d1f20e42f885b3103212cc3d9468b8f8e1f044274689992611f464a456d991632342b6880f107d1a1e3ad875704ed1a16232830e8d071b242c486818f7e1f14427402d805a20f233dc5790a02154c41f852b0b851996280883e8b2f1e842cb466394da2a0a31dcab703ae2ae231cc5c909b516562be857f0b2918d63cf87808c57234c2ba46038e8a20fa300c7d70bc513be1ce84ee8be320e4359850f0c7a147a2f4c45d035d179e1f2884c8bcb1edc47a87ba8b2f1ae42cb45e390820fb446083f08bc30fb442045df98ea0a9c63b420b8d321a8c10585dd912e080a282c22f0a090d0e5e9834317a917566228c470f961f3413b45cf8d3208bc10545c58ffa23cc40145c386c622d41af45c1974a2eea2dfcc0f054230422dacc970b6916f63cf85bb85f60d7a2dcc39d087908f6365823d0f7116de36482768acb159465045b58aca327a2c2c585107d169e29585528b3317242d784e08b2f20944154595902a204c427458f8b1e15c22c9c205112608022c8c6990a52154a2c7c8d10ae5163640c85ab0f65162e41388150d5e20aa2c4c7b512021ee228fc51f1071161e29284f48b0b0c4c45283148b07181c305884e87bf31141ef8c468adb322c2338c8c8ad305c422345678eb2213a2b2cc9b056632722a6c5b30f65152e359851e8a37134428d45438c8218fc139452189661fe228fc8190b66)) (q (ReplayFast.packedGroup 6 0x22264448840921713e42484909846e087c32a49079082041c482c841080a1a42481c5790a1615c222dc84302f2116c21e48ff8a22124247ec5030d42154247ac841022a1782478c4c50bf6051c2b748e9842208ac10348c98d322322332c3790af21992473c43b08ee20e2472c695113e1a32470c7d50fcd23763ea84250ded236e41e840d00760aa2441c1c711060722466c5ab0ca9232e34a88c98b961a32448c7d50fcd21f622a88908fdb20d43f6887d025d231e41f825f067a0c5a45fc11d023e0e4a384c3a3115d05fe27d87090b1505f60bf817d0f1522f628485790aed22de41c81d101aa073245ac5d90bae09ca457c889106e176c1f748ad820609c2455c07d0ad522a6117820c914b1bdc37d82450299227e2e985d104e50e6e1cd839904e1217e17e809310bd0abe15588a3055d226e41c81d300f2071a44cc29909b1225628085790aa9224e2a087890a0215e434c855488cf100c444416188ce11543d4415b82b6058426c4871842a02640b5820c886b10d444841cd9072072c43881cc9123119c27a488987de222c3ee4777873e1dda442c0cf0826098421688bf077d21fe12a87ac81f700bc04b80fb005521ee355883890f306240c3827090ef20f4019886690eb09643d64125824a2214093486d82a2055413a486980e20c3a433c83d04c2104c154486388aa111a42fc07b0c73019431c485d906a00e40aa87e890b7100c310478b85360a741384241907a1e2c1c2883e847f090411f87b284c7098c41e485997be2f841a18bc717522eca1dbc40310820e541db47fd85a220f23a6cbaf17911d2e5d78bc28e8b2e1c5ce473596ba2dc2394cb5d16ed194e32987448e4f2af4569467b957a2b622efc445154d161e5488aa68adb2a44556442f885e2a0a033c06714bd12665228a5e892f019c52c448f948a29621f8c3730e9a2e221b9c3570e962dca1abc37306ae0fc42478b2486e70dcc5af4357892a0d5c39a8aea892b124c3938ad48927120c33d8abe890711142ef8aa8888b111424c8a92888b10bc24b8a84885f0b142418a6e858b019c2228a5a80cf10bc1628a4680bf09ec04880670306017a23fc72909f209ec31985110b0d037e23f80de85cb0b943fe42b185ca2764158849513d910be172842f0926276a203c4070ad91d6e203875a8e9f1d3c3ad48579886314a42acc4118a5214e6218c5090a33104628484b984a30d2424cc251865211e5f98470908b2f445f2483b979e2f92419cbd117c520c65e78be2905f2e945de482d96fa2e4a415cb7f1725209e5be8b9490372dfc5ca481388622da219acadf066920465708334901f2ad4564480795662b22401cab5159520065458a9c8017002c53d47ff801629e23fec9d9085d0b963fe82e513691ff64d889c688573294215448b994610aa240cca5195110466518ca8864f0c9c5314329864e2982005c32700162992191c32314910c9e3fe841109161204194832714211ff61918a4c8ff70c8c525442b994e10aa2b2cc990ac915b6644856c8eb7321c2b6475799061d6a203cc5f080d1d3e62e8406890b316c242474798b21212238cc0108e1114e5ff84528b7f2ff42df8747181116fe2df8c148e9b2dbc3a5c37316b510c6595843088172ca420543f7964e0fda3a2cb2307e10dce24787450e962c841b98b308e971d3459f47458e962d3219acaf106690f7657783dc87b72bb41ed465395d20d5a247c735091e1d14573865315ed1d163a78b048e6b2b44393cabb0cf72a942efca8f09332a0424bca6b0907295c222c2c5148510be4f582b0858b12541628483088a28244f4842e858b0b1451a449593ae124e4d889c484a32514128448992860942215c48908561d14659442b885632ea244c49909121d146584489885632e2203c48918e6101c63444898bbe31f2242c48518e2101c63344858bbe31ea238c4710e8e3032238c5bf1831114e22987471815114e2df8c16886310c422983731671114e3a68b4688631d2c5aa440b881610c41b98b3688631d345a2440b8e962d4a1fbc3f708160dcc59a440b8e9a2d0a1fbc74b16a10fc61f883f706e62cca1fbc74d16810fc63a58b4e866b0cd41f8865315fd0fc63a78b0c87bb125c1ee865315f90f763a78b0a87b712541ed865315f50f6e3a78b0886af124c1ab865315f10d5e3a78b0686470c8c2448329141a11c2191c2c514710ac6158848508a610c450542b1858a28da128c40b0e6a0c8c1ee835707b61d5a10ccc6b0faa31b2046c001107a0ac4014808d04a1044633d84f081af08541098219029220d202ac84107e20fdc08f8054817f0a4408880d7017d1c5e10980cf035d15765e98bd50dca1572385c6c90e2d1b0600086e70d961b0236cc8370c0a1c9a149c00105251b5e13d870a8193074406486d90dad1c3613c870c8da709ec03d805e8c7309ec36945978002095c1cc8250801300242cb45bd8c7220da2ccc7a70b79162e13d858689cf0e5427343d38012162a0e1c83907a60f5c0e14239846608e21f6c3ed108112362a988d50ab10ad61018889040d04ae1bb82b508121232094c835025221ec09542978f621662047c297011d17ee2fd88368887110c421443b8876210a32ac6551071194632888388bfb17f441b45ff8bfe20da2f5c5eb10690c3e187883e8ff30004360479d856a1232291c2970a45) (q (ReplayFast.packedGroup 6 0x11d60c28474938f0e941d3827085bf194c42442db96b22d820d6c2db05be2132021c2c5085e198c0ac8a528083010402181ac938b2f6c441c98f17d616fa029c883107101460278053035901260248051035924d62aa88cf0aad22ee304893491631aac3464865857e1f8a16fcb8105be2e0a16dcb8317020b6c41e4781970222c45c14443908610f445d84428df71e7c26886fa8a271e7c2b5428d8f3e1e243c0412f906a04bc432812c820b14c427c86250a250406080810504e106be146883c809b06a402681ae938320e4550865d15562b020aac09b0f1504c60aa8130929b20344a646b183a21ac2475c8370b521f4c2fc88eb0bf926fe04c82b48a271c9428984909377047c006828f006226ea4dec03105510fee20083fa8c9f2b1c3278aa115551ae617584770d7121ce1048873040126ee13886bf005526e626785cd8b9a26de25c82e2925f24bc33082768e27173438645e7988a311c38985e6914320f415688a10555238e47189b5880620f24d4c3e704ea1f2c4d449b38a6630ba189c8a1062526be280827684bf20fc12f886a914f0ccc453833090d720fc18b886b0621238e4d7883c8f6f1ef447187b693631a5c2818550935720d420689aa935f0abc01b86d4935b000c1a48274935700ec09349a9800609da4d3c83d04c202924d2c0c70781268e3e983ba934308cc32a45478a8e13aa4cfcb6d171a2d6439a499d8a7623fa4cdc8190f5d24fe04c893e92af210c0c284a682d30b9c04c838d12ad059e5338a6902ce05a413a46df8af21b7a4ccc83d04c2100c15445738ade235c2b9499789a215ba4cac2e904d621fa465c6ad119516e642184550b71264e201842c932320d4067803312c7041409345219086206429048b393aa03da186c83f061a22cc1874933853209da489c83f101a253a423c83f11aa1cfa10cc21912651fee10c89128ca7258c42345bf92c616fa244c4890ff50d5e490865284a31224490825106ae2dda1fbc92107ed124e244825109262b62205c9210815204e490881286531224194432389120c8a033c2510912019a193c489064d0dce244892104a20dca2efc48904a2177a241c48904a2120a1f8c251091224841f88b9c892f09442448496892b1224128849492cb0944244849315a510be2448251085d0b162448251058903de244825101ed11162448251088a2ab2400c00b10011d3e10c874e880f0864203475b84321d6a242c21909091d1e10c874690972594425484992ca2122229c96308a511c64b18bf508e1263e4b28c208a67259461141138a5e14cc1394027824e009c096410f821e044c138498d907e09841b882e7061d262e42084030512080c1f78989813602743bb4987823a047c1384985906a104c093803b007e13c24c1c3a10eee0e4c04d86d2930318ec562497f81da1314370497d871a0d7a4bdc7d50bc125e638f872104e525de41f82e709b216124a6c789129925d641e8031055d25ce26887d30ded0d2e11986b3039107ae55b81eb15710d161a2834b10990ad610a82b492e3279c2c089e492df26b429689ae856320fc5d58343056125b608a822f041125ae1288489058a198c217860d14a925a6206810712c30fbc46287e689870b2c166884c896f130c25b82e292bf033c4af492788ca249a4afc03b082604c242bc219187e24c442b875b0e8e15943ab85b512c123b632888ed0a951ffe14483790a2f145c1b1400b89121ffc4b48a5312ce257c00549698652002a4b3c159147d25964208c1b07463072244ca0501a2281a128c96504a212f42444965906a20f4244803f04a1258e5fc838517ed2586655842a92bf0c8c193495d883a0fe24adc60d1481011e41a802f080a033c093402d808e00b4015495987160daa4a0c9410f75255e1ba836a8a7f14ec29f827292ab00bc01549538af6050c2ab49518afa15fc427494f907e098c4a6c5030d75235646a86029297094c125873e8f2709dc26386e08ae315e42848570808b00b4022802a8b17143c2c543858f260e1441e47938f2620fa4a4c4c71289251e019802a8a9f052c0a1854e928b145428e44f389e620da4a1c6cb04e501de41b86050b5217e2030c07700c1250612487b2889311ac2248446927f086c0838204927b2104083893b880a0fba49cc07f04e9233641c8819119911d623a844687f70fec4264917845e245a49bc289107924d63028276926730fc42b89131263313462783df186e30ea361c6c30ff1249e038892682cb299c0b28a68925f2adc32f8ab890db103c172c45f0f390ac65d98bc717b503de17280f705611fb65b08b748c37299c30d8a688bff168c35083d082b3299c0ac8a68869f2f4c1a78bd4806b20d413a886d006a1fb2114c8370b521eec11485fe925b30ac61d492b8822122a091c837066e16cc0914929951a2a52493c0cf03511a9622b84468cc32adc3308ab8832b2f4c3528bd4831f06540c78740924b033c1e34427884e20da0c0c181030609c2491c17502ee09c22c4c5a104e507de0fb82370b11248658e8263163d16762ce859a8247048c2ff491f8f4e131c260491d8f4e134437d48cd90721964466491b84ee12bc363874892332f2c5ef406180c21fba48bc1150401245661e8c4c86130c2413a49138e9e1d1c2b28757082216d424549118cb609da487c235109924362e485cd04e5) (ReplayFast.packedGroup 6 0xa043f182cb059a11e423789ce80eb20f4420828102e60014301804904ea1bac037884102e61f5440787dd023e07d43bb807505da1fba375c94101b616cc44d469f907a210414088d514b6003c51e46458e4e0d5a301c83d050227c225ec4bd0d921eda25ec0c90f5620f43e58603097a0e7442046038192295c12188468543032452b824314b218c436287b7107a21043e5840314a2296431886c50192090c3db87bf0f8a1fe4375800114ae291441088250ee21dac3bd860314ca25441228a5705421a0434f86450aa929463d5839d14c512f61308a50807f12f401f883494cb20f44208403070626640188a6494b321041228a6104f2295c1218a59107a0a0420188d514b6004c51e4a6594b6017e03d82ed00bd298e52c899d14a311541e444a384e21afc25186d281931cac12280c90c62132c3e986c914a11c4e13087e2819321040648713038a1f4c4a047138e2613aa4dcc5350dd226e252dc777130e0fba389c7750e25032641a883d0e3620fc5228213106a10340678173000a032452d8027020d29863e986c90dd2297e26786fc94b71ac413a806f0361091612282650f6d296641f85030e7d24961ce84571249295e123826d0f6d29463cf86e90e05293e3d3838d0fa61b243db82650df12936420839d075502fe06380be93fb25bc4ea8971058922ce4b788b2849f2a5c55589fc8487090c12787b694971a8c5bc4925880a249233bcacf0ced2926522884108ee05cc4614a4784e201ec19648c3873a0bec352444191861102522c8390b661f4c4a048fb873a110a0f0c49b03c2130a39fc83f0dde23ec39f4a438a2a1d2251ec617071a289251dc84108060e743ee4a39820e28de20687e6946b13ec13948f78f7223dc3dd4a33842605e4185499d84c609844a645578aae155449a803f044e049a4b1c36d13391dfe41a802f12c51d861a487610efd0b865c082e1170528c61ed8ac115ad28be5c089a917050ba61748270926724cc3d74a2d82d608224a6c94d107d26d606283c0809f0c3c027831687b7212c1ed435790960d5a1eec84b07b920464258810866b212c19a437390960dca1f8c84b07e124ce47787aa851b14ac146477f926609d202cc9b51081015e02c80570259027e3bf809f06c108662df8219184e30aa515c22f040128a63cf88a4944f1b3c1348972944b0dc4173836a9447084c4544a21903216c44a04a1f922e20e250ec843101a1c543ec4a1b852a286621285e289bf210c38d84de942f033c109892300d206a250ac84310521c8c3d74a138d6e2efa494cac50c9e19744944a1188ee16c441c49a1840a17744d04a0f88ae11cc17d8179088d0e8e1d18840941b2104206810707dd187e533861f14d1282e41b84d10d5a0772504cb810e1e2e0a4fec63b158118be42085cb13fa18ba503c6e9099e1bda502cc45188e1f344a54a03899218242fd49af935e20fa500c00504ed232e414862d1195017602e83c88ad714442b549af935e12c24ffc4cb12fd27f62068834839f07540e7884c8c6318c4319827293f716c42cd49f985fe1eba467c89d119e2252425cae5044e2b8a193c84b064e223c52e4327864e29d2447ca6714d229544478a5293ef2e6417f8b96929731144a58c4690f71f5420e87ba8a7b08cc106859302d621ea277c4ef108514e629c853d04e527d627d849080a31df40d78360809309d4358806f008301240288041011d27ce08a820c93e320f41b882610051263e173838d131d27be04c821b0bb927b641b823309a217ea2eec5dd040927ae1bd883c931f09fc4c749cd8426248c101492b906e13444bf48a982d622a22e1c5290d1912165f383630b860db441f8ba90bce1d344288be113a226cc61e8c4d0eb6159449585b50eae12146248c3b1856220c3aacbdb17ba1adc5df874a8acf1d542b3499d86ee21324cac2150132080a4c7c37106d125fe41b86b3066d251604c87fe913b14042bc855690df1e8c4a241e7956e079c55c4315907e0c544378316901f1f542f144439086115c2214803901e200c55b8ab9155e2a8c44e8aa0924320dc3e985bc9093004400b839304d20e3419646539052080a299c6530a6511c6238853287ef11c442443db87b60fda194c32914e9212e1938a768a6714cc42545bf8a6630c2218c5bf17ae2fb2205c40b124210c45b547db88162d9a351c40b16c916fe2df898e88a72fc422946178136273230ac343107e065430b86150ab9109e3ed8426844f089c351883492d3085404c8115115113f638884fd133921a641f846510d1257e075897e923f088c4af491d92d22102473c38d123922be1c6891e8c5f22bc42044678c5a210c317862311cd0eae420828908cd0a1e14383ab13291c4e26587128e4b1c944ce49a98e0e0b84387893292970fa44d448d5873e0ba412c82928307060c04d82fd0da521b6125883f04a623544a54381870221b21ccc39905f209ac38c4765884608d43b246298c5216842e8859a855f0abc41e43b7876e210222cc4590fca110224cc489093123b6476883893d3205c3d549e7901a1ea24f2c0ab1099278e31684f493c3272c47e49df882e10844e749dd813a0d824edc843101a18c425f49d98a6e1aa431b88c893af210425689d388060fba4e8cbef08a5012e025802a939f085c107884c939b027413849cb897a0aa24e4c94104ed)))) (q (q (ReplayFast.packedGroup 6 0x822291c50b0a4523de3a8874290c3198c2b647278bbe18ec39345f7899617da345c57d0dbe15fc2d4868b11ed157641c881d0a2a1acc2d988ec800f2944003855c8fd304b443087e8948b2e345224abb95762b02564c98f17510b1e46b82c682e7207c40c884305f605ca0a3c147023617e255dc65d15451cbe55d835687cf311462385d507d20f9c39742498d9209243de4a4f8d92293a080c10104052b1e421818502e5215e42b8c2718552afe2df8c3c957b00fc2a84abb954a1c9a524cb81170628245244ab58d9625ca4cfc4c70ae525463e08950826b04d42a84781948a1e044cf44438ff218ec560434797a62f541a3834d109909962218842828329540a08a52849309941244ab395b60f723c1c06f0f0518ae2b886df0c5529c653889e68637121c18d81c6948f0e4c52340c39246030a226c44d088d2ab65c58a44955301ac24d42c3857e0b0c2a442d385a6073a4b7c48f0cc50a0e41e828312dd08664e88bdb04311fee5ef82df13a21fea553c663152d08664418218954b198c2c3476197a62f541a78760953f16ac3e685e481bf142406f49c788ee271a398c07b0e611d1639a8a2f0e891d863b38760953b0b9c1b447bf8f7e071a549cbc715232e2c5228bb28aeb06dc0dc832c831f15e40c78574951f13142fc4a8b8246272205bc0c1016e020c4b147f9952e1fe24c8c83504262642544c033024d1fe655089c115561fe2543cad707b52a163318a97155506ce35881b29507270c4ea89710bbd280e0b5845d03aa1c5a3d6c2690f59271e4e386a4892b12541ab49c98452272248ac41310f91fee42889b3122a1fea3abca03106d1d565da8bc70eaa1d5c5ed49a588ae2692540c7350e89293e3838a4e94ff20f41bc82a893c7210c40689e28b07160c25540818402020410148b98a062034126436394da22e41b1405b800a016a490c83709a2248253ec0db09e51b1625d857b09191b0e36286c294f708bc41c4a79939615423b1c391106e09dc262876294ef1b2438386f88ddf092c37744a785f6129a302c8350c0a168c2f54a75845a083c10448d994a6236441b4135826a1552537c17b0c6e080c1094a6d870a1e241b04a6b8f121542532c7a70ae1236624b88d886c70e143c48362935b0274491495b82d625b21a4cbd306922f5246cc66312b6010a2b8c5710f2522be07687928c272f4c5ea834f135a06522c5c4fb0b1509261248a4e8477184c30c827684731c3c45740df81e203bc36f857511a615c206ec23901ba037c11d47f18dbe257c26288d90ae9030e06187f094c71b7c2aa45fb8236051c2fd4a61849a1b7a25ec0cf0979297e173849e9187230c2aa497d85fe1c6c4be42bb85760da252cc423130529465e9834717a9293e37e88d30e011896312858a94931c1c13b49f7845a08124b7c83d006600ac15e82ac8eaf0d0c5d44139821a04e42fc45b58eae16d24b5c42109851a2623483c0897b11a41e042198d120862021c4bd12de010a242c6890909215e3448856909712f44b7896a8ff71a243fd474593ee1d12128c4bd12de212c128449392de12f4249482f93ee20ba2e0c9f70b81019e4b780668bbf25bc25e85de890725bc25e8482892f25bc24b449592de12f424a496592de12f44b2442f92de12f421742c592de0b1207bc96f01ed198e25e8662888b12f44b78444900312f4400400b897a002c5458a9e8acb1a242b245b58d1216d2522c9f7174128a625e8a8893cf12f454349bd93ee2e8a4c1c963109a0e2c1b449818b621eca488c54f095e09dc125874292071b343de42b7856e1f8a473c6591221236e2818697107a14a436f85590f2200fc461c385055122b606287f090fb033c22b83c0908f14a43d189030f250fc641e837911b50dce25e89f712de0dcc3a286c107e1203e31d8aa0800f001c42647f995862a342c342eb85d627e23e2c4d1032222920f1c1e3109919ee33d83da8f7f036c2fb47b78f3e265a3d5c50f02ad036641c80d903991c2e0c88a288dd7210c38d89e68d831e045b646898d12324c40f8c948d131a2441c464f9562193a2dcc455108611a443e89010f51110e0bc84428b1312e42c444bd94fa05ec53f444190821034444443b90722a8c557898086ff02641bc836086f7210c17d847702e5071642182f10b71015602a8a49108505ce42184410875015602a837f107e1bac4bc81c50fa6250202ac84106fe01541228a57148a05cc12182790d821bac17f883d080612f41b4837b0dde01cc3e9870b1082060c4c18a5b04ae1dee1e4888107891dc606d81cc8ed71ac43ac46eb8486295c1bf88468d8306bc14a87d30d92297a15dc2bb0fc51a7e23b88c28c071ddc1f7437f80aa0dfc41e44bd89a2293a1bfc7d30d920dc41738245131e134437e8a4f035e0da2150c9b31879055e37386e904e5015602a8a49108503261c189bc80eb042c4564055907a0154201884080ab20f4064824514ae090c25e884100ea0a841218a4502e6295c064805503a2211c0668465035601a434f407594c21f4c360870b12820714139827b02ae1cfc1308465077e0f24063839f095a1df41b882e711ce185c1b540558192295c121805508ca211a02ac2a10192295c5228243108e20f4420828102e6001403a8603009209d403786eb06fe210446a846f13be178c02a81f505da1b4a375c83d04c2) (ReplayFast.packedGroup 6 0x22cc2448a5d14e22a5c222824f07b524be42188290e3613d2003c00717a50ffe42080fd08320ffc3f3490f88321f9a3f8caa30fe124263d1850b0e911fa63f488348fb30e8c1ce87d88cd31ddc334416790820e5420f83f482cb01a43f7415f94ce29a40b388350c1a20dc0b2815e918b210c31b899a911720f41b88998901f18dc3d746639086205c50a465782f60ad2199c3330f4e1bda023c8350446011a284c617030228aa221c8190a12195a1edc8b309122974538848f0cc6110c546848307b6203c33d405b80b609da413c1150fcd1ee606d87b88083169402047d78d5a23220b6c843096605b202ec05d07811a6e25989fa88c71ec42cd41df907a15240ef869b0eb20334554412b88c604aa3e1c6ab0c6e170a3d4c6df12690b3e2a184f483bf0b2416781de83cb08b448741df83ca077a384c7f902291bae33287a706d1137e421862d1052137a36ec6b1035519e6421862d101a0d32020c6b1008209d20b6c8170dc502fe0b680be8cd309c436e80be8b871a642e143f982ae0a320f4c11507f1057e0af827483cb07a40f282748ca331543a3404180d6010225bc4b704e508de10f82370ca1197607e8a368c07033413a43518d560d422d2c1d10c0516762d2859c8c5f1f0c6224603819a1a6a28fc38d06d50f761ce87dc869b1ea448084f485a72db4416882717022e0c5048b790e0e1a8c497823f95820f720b9c5810169015e420883d00ae20d4202888b15ae0eac1d08835080a222c06082131322185c09b8163924627ca09cc84310521baa097c01b0032007401a40dd971e20ba062c6450cba0b4a061c835080a030641a82130699020e4ff883680af20e402b88370fae24aa02bc839106e04bc02b813902c605ec06287d70b6622d40b9823e80af20d44208107025e05ec062840504260fcc0678203018204b404e809b01061ddc061805701b904be09788370fae24ac41c412f908220dc09785d90272175c4bc8843106a10141ce887c884f20d411189aa825f04bc41b87d7125620e2091c837107216cc09183978a960e5c32a412f908204bc41a8a33120620f21cbc193121104be4218839018a206441b85b3106a042442087d504261acc15c8509107a103414486211282242426285f90476033c097434d819e04b2062c83d018a0e5c41a400797aa0d3400340c5907204e421380c510861c8441b871f116a24aa21ec0e903290f2e22b817908790f163178840818b20d442088c5020e101456b851f0136185c06283c50796030a28fc841106a231449e829d080a041c56b89cc8187210408383ef05360a74061878a89db18dc3ec44bd9086189c50e4147923a20f209cc8410312210c3ea8837107220d456985b31032180c28f86a90c6e13b439d8193080a12f441e82890e1220dc35485b3028e048c33c866902721232384c9090e1224aa484c7bb1282242413b451f906a210420288351082041c5698189108620e456b851f02f629bc04d809d0c2e084c06783f30eee22b456d812c8a3f21045698835020e06243ea8ad70426033c096851f0136027430b8777124622b456d83f28a3f084c08388391086206441b85b30b2627344d08233053a147c31081930f76250411d82370bf2131413b4adb80ae030404180dc8c0721041f8883481271ffc1448093012e180a25ec8430c6e20643ca87a9074612f256cc8350436041c02389cc95af0a6c1cf83ee95ab13442894ad39082231441a8405079a1dea317c28914191206144862e885712042154189906a0e74202887c830f06240c389d68ff720c43fd4acd8c3217e21d7c3af075a2b32568c6cd0f4625ca2b5c4d1032114e635685d7116a14e42b54acd8c2e28ca076c0eb01d918d62a0863495772f6c2294a738512110252dc22f14590ac615884528e1720dc356879f0e1517de41b86ad0bed27be08389ee94a31f6c5bc4a3d97ba114a514ca29106d28e641b86a90bb2132c19b48f78a0223da514c8b504e6133c354833687e320f414483f09393188c473864c8e6720dc35688390e6616cc09188190a12272250bc5b31281240e144809b013a1af4506448b902e240a208c41109151ed62d487b49383185c2cc47ab8f56144a2fdc5fb04ed18464e08a868c1f183c308884e937b03dc24749bb971e279a4d7c4d10d6621ba48ac0f914a1110e5468a950ada110a16ccbcd17bd0b4e54684830c8a203c3f841e1839e0b6416941df83c2077c26141ed81de03a44d741e3956e2ae40f681e2872f0e5c48a481394ce08ec53445bb871a16ea00ac015001a285a408c17913290046008800f1375102e408840a866b0cd420545659022204a240c565090110462b28410905f26f44174a23937a2ee24f3c9bd176d0ca61948a28864f0c9c51443dd95ba0f7240fca7313cd11f640f847d10712446488883e938f05c44e34a1b84fe28f2251c1810945283e52d88408193032441e469f82e21a7a4f6ca39108125a61cb8a0e9197150446547f9943621023aac22f13d91c9e0b58968886b0e8c21a462589f21892127c24f0ff10ac63aa82b086af1c9c1ab421997662f345ef874d0431259607c8a228fe325941ab408f80de023a3e1c7c3188d124e560867a849f2aec12742d385a61ac2076c0ed0fe10f6e24983da8ff72f2c3fd4a2d842628b2564cbb515921d32565cbcd15922eca528c21302f2)) (q (ReplayFast.packedGroup 6 0x206e40d882b0d822de2519c79f0d96055c37b4a198fa624aa247c8b3091d278e28a85778f4615da4e9ca5d14e10ece1d98c448ee320fc07a886a866f13cc19b87708e1f09dc38785528f7f014c3df45a78dbe169a4bbc22b046221324aec16b042a081a014c029107921e64218879094d230e14088c2924f182427448f7955e2b121edc07d07b522be5178aac892b2a3431d84948f7b03a43de48938d8a224c13b455b8f12140c2ad47cf835e0a044b947bd81d622ba32ec841084a0a0432e43cf87461f541e787bc8e9311f423b87ce8a731e6c41b86ad15a22b5426886e90dce144429c80a704e5148e3a48842826704cc38045018a02148a2fac66510790c9626987d50bea0c9233dc3a30cc5177e2ef863b0cf517b60678026862320fc26c831083ff07fc420839f0742185a1e4c5ed079107fe41e81ff05122102385c83709a21c2a477c07312ed23763ea83f49187100c4ae4867907a0e0c01d88669097212c46148d984c210fa0ffc1ff0bf620f2458c7d7106d155e25987488a4715e43a885228263155c41e412d871a0da201cc03902610136026812c915b20f42fdc9d3108115be50585fa844b1ab42a08ad484430884112864c829706442b7814b04ed1eb61408a188cab20d42068777019e2a222a5c2570f59042e085828f128d064e32a81930a9522462a0879f0321218e420828907b91fe642081150ff11ed617888628f4305ac0e6479d810620e2381c92313290f76420840307b917b63e687b4861318dc458421d843a1e72001c7a100060c222e6c2330d5208122ddc7771279159e14481e886ff0a241bf44cf8832108c42642e3852a16ea168c2710eee22b20a1c2330d66072a01fc7990d9a1ba441e8841051200fc41b81431082100c41e4143904e133446e403f899e1ba43cc86cd0fa61c0c37b85670e46224441e88410512205c20183b7007e20f414485cc807f122c1dd8245043e00fc2f686e0807f20f438186f705a20b8c46c803f02860dc4156827704c623da448c567107a1ba44488841051223bc3ea84cd13da0b8c25c883491df13342b3883d0dd22244420828904821b343cc82e311b2103425c883491231e64366883d11de03fc120883d0dd22104090840311221bdc38182d10aa61e2441f48ef8512210246cc83d0dee1c0c17182d11465173641e86e90746216c1e28115106a20dc26785cc8e93205c44388ef0f5d159e06980e10a7d143628685670e9122361d18906811f01e404745a582d61692132c843073a0992277c47d103a13bc41c44db88f6291a053c83709a21f4c26d40a18142029c1df47d193d2185a1e9c7d107a505fe390817e91170a2432e47a5907a0a244f843d38f4a0f4a43bc83d0512222a425c5590fd300fc41e4507907a0a3c43b4433871e10ca0a8c223124d032e41a80cb02a21fa227bc84312f2278a248c4f70a0e1242330c8b311b1010e4258043106910be31d866110710ca611386970405022e1948a67064e0c8c5208a3f111a29a2043c08b010d024e0498840849f10bc127469b81a61a6a16ac42f05a91c1e34c87068c0b181441a42dd8c7e0b72413c82710811f5e29487d68cbb197442048f791ee20fa4f4cad71081275e539884083db03c40f645c58b8a210a149c301052502fe1d080be86130c245e94939907a0dc443b488793d2210a00ec01d0032057a011c023003e057a18ac8871081096e41f825b067a0c52485c72d1215221e144883c825b0f1c49c812c8bc3033c209842c83fb21042f088870fb90496092883480b307f44eb8841035e0e7c02c87dc8053100c0144ab188061f72095c217025507f64eb8ad313ae21040fe8ac1107907f604c89d703fa151404d809d06b60d543ea876d156224d2569c837107a2b1e4208ac1873e0eaa558c841073e1dcc0d784d100b220f415b8a090db2095c36f8a770fc5275e04d809d035e0164507496f9082100c507434d869a210a407c80f1085236646c896e859f0b3c42141fd813a026c0fe8777108107f60fe8837035e01644444865930e178216bc34d10850ade420883d08061f745078257056e1c620fec1fd107a01cc1ad8355107e098434241fd9082026c04e877709f6140c0ab81fd09f6055c148861704ae20f20fec6e7121a01cc5548355035e01640fe88650fb907f641b84d10522185c04d883d0ee60d6c1aa81af00b21f4c4eb871904ae00a42d681f503fa1b3c3f188390eb21be416b86b0955306bc02c8888946f089c34c82068627119412c83128e0f089c4ad430997aa0d3c18446c78d8e1be438387e29273009c49c4a33807e0aaa50ac83f04c221a22cbc1550136027430b877710e9021e12c8087011909ae13585968e272104201839d111113b6421881909d9154e41e84030e25094e42182fb158d091e12382530df10c3e24685590aa601cc1c2830e941304241f7496f94a620dc41a8a3f0c1a25ba302c6a10c0927fe14b827293f71b3c3668330936b210c3138819097d118e18e8bd285bb174423142d5849e2a1a0f0cbdd110507460e881d303c20b5416e8274929b20fc38d894c8da310144da44e5907a0c3c15480731579029602780a48627033c3684293875a0a4a025c27109ca043c0254311907e0c4c1884929952a10ec558892893e7036c2d9873c9343140c3c485549337098418c43db8d6614ac2688512849f) (q (ReplayFast.packedGroup 6 0xd841178a530fb6196c41b860d015e270c4b88497154e193c0058803046208ac119838500e6094c398883f052a0e7c1d0861712fa0e7463f8395186e2ea4432838d06a622fc1c98be70416180401684f109761fa439a8761107a2d64015875306ee159426984f300ee036c2d98aa3155618ec3fa86a30b820804039883f101a244c0d0824d11b61772100ca8d154a124c5b086a5137620cc100821303e228fc567833d06e609440e98bb315962f7c4e88471184e1212100c201082e178a18dc295082e178a100c3c7109a073c44083b508de0c6a025c0af052a0e341cf83a10c2e0e1403982530e6220fc4be8395074628dc2aa838500e6185c51b84f1107a1fa414a82fd117e0e4c0258201041a00ac41b86ad0b96134c3008197066d15561af852b119e15543f089170402081c41b8109130e01ec3ab824308fa20640cb81c88eaf1b7c3ab883711a21f4c36c47e1852a0d7c41f897d0e121e1c41b87d70b8619041fc4743849a1f84121ca5704861d0a19cc26701420ce2398c73111aa0e8450d883c8e63219446a8731130e1a42434c295084a07a2432c4031079207e41b86ad0b961d8a3bdc2330d5a0802129c84308ee094a016c11f005916960c286b889370e5420e82811561126647181d110790abe10489ad0b25077e1ca877a821f1264538881f111e123a020c10f042a22a201bc34b0f7d00860108215107a08742d281df09360974157803700811a6e322815f154917a64308a310d3618ec2f4485786ea21a2417c9d512e2125a40dc5bf10ad17de07c8a5a8bb3134c2794149906e17642fb411382261a640a4475d8eba22ea400c65b08751fde29889f48bd32a8455243c7909a073c2f443c3878e228c1e147f590722a8c31d8aab047d1fae3cf8a268e17150438540f781ee29c440f888f13791f6e1b08a5d103e0d3452089bc8763177c5538a410c1a0ec451f42dd90020b7219ac56d0cb6200c21d8334845308a441b406786c2019a3e1cb9113cd1ece5c88a228f632e4441747ad971e288a3cec7db10351a963ed8b7a8d471a8c40d469b95862a1a045c08b1535002e045800a864f0c9c54c465b864e2a6a2b6c3270015010e021856c8bbf010c54b449991661262244c8b3091103de07b84988baf22fc28f424f8a82224a044c24f0bbd021e044808687c70f8c420421f8746087a1e8c3d11081170e2e885c28aaf155c42145c9916221022a5c0e7146514ee41489d8894f1ec443c437f8a560dfa0b4c29502d101262538842803f007c02444918a76124213ec27d0a9516be3d688408b3723ec421458b9116210227bc9031081122e499884289071c842c543fb832215ba1f1c11510b50f764bc84ec85bb200c16e438b843613da19acab306690b7616e833486c303dc244415590722a8c31d88f681c7188c07185d10b421a6a090c65b0a010206040806b1079029e41b85d7106e1ab405340d1882a260a040c8350fd61fd4390871f05fe0f74068871b05fe02041b2883c81a305e404e82910c2e026c1d28969138e1a9441c8a11024203443d986cf0e3220f2090c837121a2862068c7d511ea0554420408190820e741ee80d1090620d42e48837021205e4101821701020e3c1c582ff1082112443240d189060f743f587f50fee0bfc4208361031a0e3c1c5848b0b3603441ce896908ae1a7c22485e510720484040820307f6273c1f183c686c30bfc38d83dd090621041c7838b05221e2c1b08179073a1a7c2248839024225ec040820312560fec05e84cf03d1122e2d785b1143e20da241c7210e3e20d444f87f30f8620e434f884087bb25e441e871f108220d4144872107ba293441e43dd906e24341ee869f0faa1e72235c983089b11ac226433d89060cf223ac2fb08e9087e1ca821f09cd032646080c90eed0f4620683d0843f087c24548798b5e268a3abc8370fa61d5c1c882768fe320f441f826105e202921d3c3a713490cf606287f0819320f413080c8860f0a24183425f907e0cf412f4865899e0fec1fa44fd906e1f4c51442d189e620d203ac07505a1096e41f82e704b501ae420839d078900860108019042a1ac4035816b0eb1127631884fc88b7210c24e845a824304540908781943220da099c1330ded1cd61b6883c8763056441b41d38f022ab2047c1d30682023a006c013001a12841d843c190ca210200bc017001e004c42186bd10f10e0e5568a450d821cd2152c83f07062852151c2570781049615182a5024908a611488f104ed242629d850f15a9162e31e858a920b20745214685907e01a434248bd83fe147a458c777120904e642184df120204e22e1c63f0d5a170a427c1af052a2b423afc8410512247232fc7091161075e32f81d710711d265e9875f17a919c620280cf035201cc09841898ce2062235dc4c509d115de26885768ce3098c35d466d81fa1014310437f8d660dfa27bc1070bb90f4603a87e686ff13443cf88bc869b20dc529860d13a50b764948ab28397210408a86710ce619b41198697108620341a6871f0e421c6c17f837f14da100c4d886ab0c42162425c88390e920f4427b81cb01b60b720e5c83902d6075c0e54101842604023a8c7511211124639684908d3b146453d40498032008402446618a861f5a2c3c6610b0d10de1d1847d086e1712349c6930d3a213a523c6cd0fa6281a415c4031081) (ReplayFast.packedGroup 6 0xbf417c81b500ea264441e40b18eb201cc2a8866b0cce13d2050c29510ca008441a80310d3e05ac08381ff0426083412980cf024e009c05782fd05f21fa4294836312fa0e342348717035206d40db81b90d6201cc056807504ce02842a88279065e19ac33388ff02d902be3f4821302d607fc1b18253019e25f4446838d0f0e22f41af80b1015e11a438b81b703720ce435840af82d624bc443866709e201cc3ac876b04ce15d203cc865004220d40838253111a00c40ff883f052a25f41b18913071a0a5441e85fb07420e7426f87e706be0a0c1c94031804220d4083803104261772018c021106a041c04e809b0b9100b603c846f03b60722010c86500421a44010802d117e047430b82690e3220f2016c0af082e00c401640af852a219401087dc806311e41188421086500b61c68295117e0d7c2eb8731107e00c41b1825302d600b4432802110d220dc05788bf004209a438c883c815f261c13d818300e602bc0f7820f032e066c0cf80b3107a0444259853501ad044603d896308de27cc0e4881910f60f941e140b3852a1f72057c987030601cc13d838d052a22fc1af85d7107e0d8c0b588690212081c2958935119e1f742bf8233052a20fc1b1897d02d620dc3ea841d0ec6075412689010966202440280090996160a018c03106f220f2018c86500420a5404c85d70d2100b6129873103fe0e3401688bf0fc100b6432869100430e7c1d08617052a00840c18731107e261c0578709106e00c4300838504a625f41ce80b302d60444398883f073e0e8430b80210306261c3bb80af0e120a54129839d12fa00b441b860100621ab42e580b302d600143b586b103e2134419b4111903e02f41be836f10e2085411887590636073a05ec529119d02ce41f880d0cf219fc34a8385107e140c12685f5103d00c61cf80210306261c14a8731107e0e8430b8777015e1c2441b8601070a00b4129897d073a31fc1ca8865071a090c119822b0462225c4ea8201022222e4384883709a21cc441f80af073e0e8430b80210306261c2ee80b3070a089c14a88650eee00b438488370c0202f41218233045608c444b838d04a60e541ce8c7f12fa27541d182010222001401881ab0fd213c427d883d0d620db413c85bd09e609cc06d85b30d861bd428e807d038e11bc4ef85e283571ac441e883700560ab426984c309e611bc22e80db0b66226c30181aa840320dc26880768223294c3ed83610cb620dc30685dd0166270c4b88497154e193c0058803159e2acc20580bd044e180461b8ba9107e044436f8a530fb60d8432d88370c1a177405989c312e2125c553864f0016200c5678ab3081602f41138609098a080425d84e90bf2140c2d387fd0b662a3462a87e717ce2e04551863b020217a420b8aa50c8a28fc3ce834716c61704352825113762ab44198bb3179a2f7c4e8847104322d641b941118ec209dc08888cf0fd214ac5ac802b0d46134c2e084f30b662a8c6138aab107a1d4c5f38b59159e2ea431d8101146228fc5b083570d4a1ca44dd8aad10662ecc56582df090a0dcc54682c112260ab2121c39f0742185c0108183130e164a100c2270166068625d84f0815f1fe441b839f0742185c14a85170042060c3bb89870e6220fc43282010b9617743f381a10f120e7c1d08617052a145c295883d0042060c3bb802d04a61cc441f897d10ca05ac10b820f048620fc16480af00622782121c7e304ba00c2100c83709a205ac1298731107e0e8c1cf83a10c2e00840c189870eee0a5428b8789106e18044bf883d005a09e44be88650ef616f4100883d0eee0e7c4c3897500220af42f14201841614ac4678763000a00c44e587e309e223f416682cb09f61dac13986b1042e1b0c19b877312ee22ac23787be8343012c41e40af859a1ac4210896b08de11740d580cd076a09d41a28486809725d415e801080630ef41dc89130db90086398883f052a0e7c1d086170096145c3c483a1052a0e7c30b804b0a3e0e4c2eb807310ca0084113821509e21fa4155802b057a178a010c39f0742185c14a804b0bae145c0b582530bba194c32f839f0742185c14a804b0bae22a441b86010a7a17742e583910a2e05ac10682310e6220fc1d1839d015e01cc129897d072a21943338743049e00841cf83a10c2e0a5428f8393006220f2010c02107720aa2057c1a109be1772025c16b00e60e14057838d052a0e7c1d0861704020d7c29589350e6220fc467804b045e094c4be83950746090c3e98836848707540d08a8d0c7601cc1c280af071a0a541cf83a10c2e08041af852b126a15fc2be857b0e6220fc46789c312e2012c11788370c1a2754529823304a625f41ce8c7f072a0e8c5d4822703de084c0f8819709e2180451f8acf0fd22d6416a833d16c21ca40e98bb3054e2ea452988370c1a0b541b087db0cb6125c553864f10c208fc5b086a5067a1ca43e1800b1006102c35185c1179a211441f802d00561d842698bdf09e601dc2d98277154609341218373102e1f7c3a68c27177e2f6c1fb874b08a63154218881a854f1ddc03d83530dbe134403b41d58afe15f41178837046208ac1198385107e0f1c08489870ec601ec126824306a620240ea8595054e258c41e43c7906e194c2ee87d70e86207a1a9c83f049a1bfc121880908fa206440a86810f72071a100c04b13aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c146424394ee09da120c40108be0e1c10e40ad8e5a20a40ab85370c5a1cb439584eb11ca02b42e989b6841b0eac41e42018806159a0fbc403107907ce473844283231bac0c841ef86e20a243b484e482b3186c30f815883af2efc0eb41d9871a09fc51241d790b202c45e541cb977e20ec4188bcb06862ea40c140b18f5a02c43d941ab8dca1d240d541af910631146238bdb0f9a0fa430941ab8c1e18520d2c2850076104c12b8a7e833727ec199415f96c62dd40e940f39572075c55b40eb81d203ac524401b81e203cc52440198032006c0cd415b96b2060a0acca0102bd035606a8888829f11b4223410d9086205c50e403380661dda07fc3831765024e0c2820080db053c42180ff107e024c316883d108214bc36b806d0abe09040ff40938a5205640a78843107a1a5c0e588410512045442d80ff107e2034276850300da024c2f1810d0faa13344698979144215c42cf89c882b3309c34b814f1082045441e80ff107e056c0368093138612242b682890bc61f54281810d08062a8c41c8bbf18fe31545d48be716b230dc0f98159019e27544b884cd09a206bc52a8a71092e196c40081db1006159435185c103de210c34b8289022a216c41f880d0a0606940d5871f03b207fa0f7ca4110ba02243b083e703dd07ce34b814f1086210408a883d01fe20fc03682890bc61f54281885b101a20d426681a503561c7c0ec81fe83df060c3fd41d9851220fc281836314c209020d5c839101a18b4281869704e6227c2d084e1045e069e25480db0f41069631685a30c9a07dc106859d128607da0adc843101a1c5440b85c507460eaa0a7ca4d1079051630b851682372a8c08d8838822f0e742fd40ff907a01b44208a5f03fd03561e787e680db01b44218a4d107901b634b81cb0c5a14dc414868d107a090c26980ff0bde01b440c882b022e05143168243027220fc41e882903961a5c29b868d022e03fc26985ef00da0dc41738261034a0d040ff882b045e0c543cf89f10fc6289428f84d9063e0c8406f80d50f1e06ac4d48325106a1c040f785d10c4a055a0a2c8cd028a1dbc275884103b2069c14488e1128215c20a2c80f07460eaa036c62d027220a434b85370d1a20e41178839062a20fc173883d06e2045c415826113e2069419d833f09b203540a2814f00da056c42081cd099e07cc1724243949a20f20d2c585034a0c5a106c6cb113d080611781ff0419076e55387f4839702b43168623107205ec1bd418d850a21fa0c1cb610165051e1ce883d08060a240a3411b954e0632086c11b021902ce35280b2812721042018092815b19cc0ff8697015a210446f856309a617cc0e582330d5620e40c1878f0402076c41e424183b6297c41f4201907a100c144883f06e2219c13087a511de212a0edc2890ffe0d8c3c841cb906a07fc420883d149a076c42082890395076e52f883e830f12cc3ca40ad907a17cc0c38841022a134c35588390ac6080441f81db106a133412082e701590906420840304c20a241b889cb0b22004402f8777075502b641a82330cde1abc42188290d2e02b439684eb09660a4427085a109aa036c0a78403107e098441a83850f1a1e1430e85eb13961a1425640ad880620fc130853705120dc42dc899913962634056830e830f080441f86ab107220f44208115030d086642083a909c508063c485370ac61e44355883910821c9a0f8c841073a24ea03cc83d04c2141c03c41ef8e5a206427584b31301061e1ce81870d710436086855883b703e40ff82130a79075656781fe836b11944cd411381a60384089418f849a063c13b41af938625c403341ab8d9227ec44c8792833320e4551863b0e5d063655581038c7628c2009c3a30cc5003e4208013001e040c2e440cb906a1014065418b90ae20fa05cc0b9149a20f20a3c83d107e11541b887f082872d8c39440d183ca164a05cc1b5106e1f4c00084d1033202e40bd818b031a061415c86170f1620e446b85990b66051c16840b9906e1f4c26881b5075207540da83a90356050c11582310466039441b87d309a2152c0da8ab5028e06bc41e883509e6036c2d9851d00fa071c1d482fb08ea02e4431844f01a1075641c85b30d6613cc41e83c51069066623981b4828720dc26881b5075200040ed807d03aa2ad40d7847500f60f044c383d70a3a146c0a181990411076e41b87d309a206d41d489f303b61acc27988350356051a0edc837036a1cf40e183d905f6076c0da83a9106e213c41e84030fb9076e19687a7156a06bc51d883c83ab0ea40d54147956a06bc0a341c9880a21f20dcc8190a9906d641b87d301c21b2c34f868e8357000441e8289138204742fd41a985da0ba20cfc4d107f6265a0cdc2e11079065e06e80b10f61060e08a88370fae041c41a416d821e0d34520416584e20e6c088c0c70859035e52987da816726ec3e180b18d822dd2057c835042617b2050c83d0806154c4508241157901e613887770da1011e3ea87dc8063041c109820c804f01ec176816480430a541c6803103fe0084512883c8043094c01881ff052a20fc4be8021106a22340838865019e0d8c03c816b0d3e084c1068127004e14a43f480af05f20bf405080b1106a011c0568075036a1d62058c0b1006207fc14a883f00f21a7c010883510ca05ac0838213041a033c0938027015e) (ReplayFast.packedGroup 6 0x26c04e80590eee283c3f5816e80df01bc0da40878a5620dc4dc820b0ef629ac4908a34803f05ac130840308ca297c173828906e2026c04e8777132617ec02e80c7130e07d42cb801f010d0bde1978838802b20d400a85e0835b06b41cb42f585ea0bdc4c342f3846628da170c8290a6e26e42a188c885230b9c065425b8a1615e42bb424392e20dca0e2c11d130e185c013416596b20dca052c7c5106d01e655d82b88067210441f803302f6071441e80a5108220fc1308371020201e2052c033014a190431f816502ae20dc41a85cb0fa61c2a0b2c83f107a0294420828906e207fc28b407988ca0dc41898078814b210441e803302f6059405281b883c301dc3704165907a029441b8835107a100c41f8261006605ec23281e102ca1f4c52f89b904860dc414489f1087e096c51286b1063e0c841a581c709a229f2143c21f0791090e31e81290a31078641b8835107a00cc41c863d03c226e428c82870251078652f883e82531b2c09441b984260c2a094c4b30fa606e2019c033107a2104052c83f06e2027404d826108ca100c1448777085a031c25080a48247309c615829112621d1c10682e1082100ce019884104c9005641a840308ca264400a8776806700cc420410b938a07841a787450e95040641f82f30d0900ce41e883f106e048c2f083130fa6040441f85e108ca2214019831306e2009c03c410188ca20dc08081070426005441c89cd0caa17342d985d90215048e41b883d04861f4c41a816b080620fc130846505120dc4095843f144a0e3c18f832109a20cbc4f886d5066500ce41b87d30746100c41c88190d5216cc0dc8123072e1b2c08485cb116a06b413d803302510cce0e3834b14f9059641f802702c9090e41b8839048620f2088c28f095a1ddc088432f906e16cc3e984d10d6613ca143c403107e20dc1ca8287085a031c197828f095a06a4491806907b61fba197c395080620dc3e98a0909a21acc295837f0f3e16b43d588a48487100c41f826108ca0a244f883710fc61f4c52f8a25096a1e9c14c84d10d6614ac1bf895f048505962018395050e05944c3828f07dd0406232816b002a04020d6c83709922b320b6c48902d900b6517802d03590cb6045843a855b0834208400390aa0ab412f8c45188e10441f480030419084610889f6864b2aec1fb82b886371e7c2958570862f20f4389828910810c3e227821c861321041fe890e81ef03dc08742fd8a7e12da16dc115043107a620c81e881630b6c058419785b6065a001c00305990bbe41982d905790bb613a874b07ee28f415c40f792ce274a033c0f712ce019a156c85505590bae3bb83aa85d3129448d42e5841a1042170c40705a3215414683df186d0b364e28747185624c2142cc2b05090b2e5ac86a2859320c4160c919057b0b7c4e882b990a20a84156c25f189a10443a3820c85532f6c21842a78b7e214a148c5bf187d0a364d98852850b26cc61f4283979a2f8213acbcb107509c65e58be084d315b440342678ada200a005c00b1005097e63f874e849331fc3ad420d98fe16d200ec01d1071067e0cf88368337229c0cd4187830e210a100c8d9107d004e1ce801283df14c448541d181ca152a0d3c39511850636073844482df0bbc0c6402d805a20e209ec71d0fed009e0b7802682672584420412f89362102021c0e70085044e319849081cf043c2ef40d381ce034c34e40e3872a107c10040ad8266092413b402b8d5614a4015406780ce29c2027c5c1106500d64578bb28057131c2bd89e2805321041068395108200a401a8945107900a6014883f0a06210401a8267101a08341d18115073a07fc46083a10a52038c41e828906c6145c47e811306ee1fa40278839045e00ac41c8503022623f434b880d0c5a1c8438f89790b12069c314402b886e253c015838f0f4e20e4420883d051200a441f806d04ce20341068679086e253c33982ad02d622ac056402b8bc61d94156816b06be07441c981cd027a00aa071c84103fe00a441f85030d2e045441a80cf107a0a241b18213130902b60e88052809f203407183dc80831be412386ee806b083442082670c5a00a441f839d027100a61068841005200d40ff839f00be010201ac84103fe013c13380351072038c1068841073a1a541d18829118a1cb43958547113e0c22027ca5f107900a642081ff0052297c41e402985ce00d4133820d10820e74036812f004220f4316813911821a541d1811500521cb439580ad113e16741b8883d04c20c543b4877511c2097a014c83d04c21e7c29b8829118210d41448371009e231c18688e10aa600a413a807314ee0a640f7425f9396154c52785a683df1b7c425412f83fe210441c812f14be20f2097c267006a038c1068841073a0e8c41480ad1189032e0ff849e80c316ac3e085e4806b00d442081ff14be20f201ac1ef006a20d404c8964806b20d40f7821b04ce18b413481391052210410683a3022a20e44da881908d20bac1cf825f03fe2304065812f006a136443583bd0efe1ddc491806083df07bc41c883503fe25920f7c69704ce18b41348139041a0e8c41488410a5226d440c88c508d20bac460883d04c207ba134c841073a0832133c20d10820e74421405b8df223e437e402383fe0b8a00ecaa301120074011861b0c3e016a12ec83f04b221d418e8316849f)) (q (ReplayFast.packedGroup 6 0x41c41b85b31032120c35982950c0205bc14a88370b6618dc01081ff00460524399897d0cfa14820b7c16f0426041c0b585dd145a009404d81bd037e0704424807482df05bc1cb8a6f004a026c2e4417d906a101406781270fd2227441b86010fce25043dd816f00ae08ec1cb8277077217e40bd82370abe19c201ec213020e033c0b585dd07e600940dd81b1007a17220b7c8370c322a3a0afc8391082000c01040a79386029a0a6c9c313aa090a079c26106e21ce453c40ed938620ba060c465110902c615c82ed15762a04546834f069202c434d40b793760b02058c0f303ce184a00acc37177e309c00a40038006210c0bc859b1081029e4ea89710b0d00ce42088430b3605f40f84031906e04a40184003800620f2018c0a709f9000e41b87d3108200cc00182890062100c2418781147222d42ed8133025100c641c88410d3e20f441b800300621e8c28d807d01622104144883902d62104201839502661f740fd81c2816320dc00185290d5a00c412d87a301da00cc35b8b6d151a270c0b68a9509120c9c49487f5107218ec5518aab12e227542c3849314a2099c20582cb032e134462a8a53186e1f4c29c85d517ce2d640588031000620dc3e987a309a21b3437c86ad102e21041e283a3043e091442340b1906a28fc30681e1092a006c0af8a81184e02c45da82ee80632104019800316da2a344e1816d152a122419389290fea20e431d8aa3155625c44ea858709262944133840b0596065c41b86ad0a5213445298bbf006220d451f860d0d32172c362849516c6057c05881d7018220a41488ba917662f1c05b40c1977e2db4528815f01622d8c0eb8841106e172c35684d10b861f5c320806f05222ea45d98bc7016f2f9c62a8837003e1f4c0ee819480631d7c41b87d3186e2104019800305122db454689c302da2a54244832712521fd441c863b15462aac4b889d50b0e124c528826708160b2c0cb86ad0a52134462a8a53184e05bc613800307a6029c41b87d3186e2104019828916da2a344e1816d152a122419389290fea20e431d8aa3155625c44ea858709262944133840b0596065c356852909a2315401888f30c8201bc5ac8be716c2072c5ba82df016e2ab45c1801b0cce07fc33a814d0cca145a05bcc27177e14a40eb89d10542215412f842b041a1d1c6268931188a311c3178c2b07d21f243e587cd0c261b8436f89c50f2e2f1c3498bb3091a06bc5d44031984e000c1e980a7186e2efc420803305122db454689c302da2a54244832712521fd441c863b15462aac4b889d50b0e124c528826708160b2c0cb88370d5a134462a816b127a07fc1098a0313da041c0188231045602dc41488230cfa2f9c148851709562ea41bb836d0356056c2f382c8816f07fc20182890fae030432a80b704f601bc28b416f906a28fc30686990d8a12540ff8b6302be0d8c05888950baa05bc5f381d105c106be3f48876802b075c5d98bc7002906b60af8bb282df2efc0eb82750579059623e84770dc5048e5e38324811b15840f04077906e1f4c03b406f8e360fe202cc11f013a164a001c0031081005616f89d10542215415e825f188a311c20883e90f9a083430982cc800700542028213020e01bc00189e9055e08cc02c835d013602742dd403796c62dd40e98bb3006d005641b806f0fa600cc001878909122a34193816d159e0b744948ab3059600545d485c1152a294c41a8a3f0c1a26e424785e909a214ac0e8832f119e20e40cc83150d3e023436c807702122434119859304f602743bb88ac811b2d8c5b68b7503a631543e984d103a21e7c295815b186e1e2438d8a4916b22a0404384a70d9a205c139805b09f614444a9891a810f2ecc3a68283184e2efc0e5874b05620bb41fb8a0502460d3c154406f80060e540378107127a0a7414d835d139901be1ca8003106e20d4197883d08060a2409987dd0fa620dc41c816b13720e644c3827b00f620dc26881d1038609cc013c2331241007e4e88c27106627141fb81228007000c0838213080a27a41578233003e101408389e9072a04cc1fa829d139a248c04d83d700e9007e02c81f9131620f2001cc5517ce309c4e18489151a0c9c0b68acf05ba24a455982cb002a2ea42e0803316da2a545298837106a28fc306848f0bd229440ad801f013602743bb89d509a225c419e8b6316ea074c5d98003107a0a241cc896e800730dc3e9832f10722a8c31d883d02ca100c144874d14121a7c14186d9006e274435b82a110660b7c001401f802a2ea42448a8d064e05b44948acf15662a545298a3f091e20dc41a860d0bd2056c5b68a5118aa2f9c61382dd059617040198027186e0cbc41c819916c62dd40e98bb30d3e00dc35b8715102e1b3441982d905de2d6416f89d1188a311c09187cd138a007c3a64059906e1f4c1098107037217744e6817b107217c413c832f103216cc25981ad018500de6138bbf03ae09d45e389d105be0af40d78122804f20dc1ca87d3107a100c14481330fba282408f841508361344013832f1069009e41c816b08f60e6428b896f06ee0db403d81cf006d007e5b68a810ea2292200ac841107a005417b8837003e0a2402c8033107a005417b801f0512009c41b87d309a207440b58261080611941738371144a272c043811f130e1ddc0b7805d063a01bc04640598806) (q (ReplayFast.packedGroup 6 0x122454680a7064e28fc08789290aca00943fc8b6d18aa206461b8971159e05642c9801915662754119822f026e05046228c470d46292c0318aa114ce2a0c0628a9f0f9617040ad803706362f9a022c83d04c22ea4007802500ba0ecc5ac89c309122a340538327147e043c4948565106a1fe45b68c5507420e7c1ce8289080630dc61381150c2e209c47083090846006429488290d322f9c28b86c506da0ddc14f81e3170220b42e0802b177e27540a68a4b137609d415e8919068e1d84116820f008a058a015c21f00550066007883d0512100c413811517522d644e18489151a029c1938a3f021e24a42b280250ff22db462a8971159e05642c98ab313aa27f4117813702821a8c52580631542299c54180c50b822d840c1872903a601e40e5801880bb0a242018888804b210441e883f001e100c3d281af051203ac41a883f04c20dc420187e310ee1e940a384650146206402e83a30eee00940658289107e0dc406688290a2d0336144840301461ddc08c88e107420e7c41f837104c2119402c823305ce12d45128a1b013e014414c8a4f14c9032e06685290c6e231434c89f909ca1da406540cd81461ddc201883f04c2119402c8235045a12d407a80cd0331017602e883e835f20fc1308465096a20e4117816b116d06ae4148516834f08bc02c419987c20efa0cbc9510dbd064e034831082fb0eac1ca884080bb0a24201837100b9028e41f82610145056642083ab07420a242018ac7104e045430b87d50b2608cc11781591071049e4eb8841074203f42c58ac7024e084c30b813f0409049e4208289002a185c4a3892281eb20fc232812701ea08020acc7a3043e139c366886f129216c426684ff120a1a1c257820108ca20fa06fc52901bd00ae3d186cd0e2a00ac0ac416f8af6267a06fc6ab01bd057e5df891882b312bc482414d89122a341938a3f021e24a411f89710085034609380d082930dc454e4063951a28fc0878a95106a010c1628062824f085c1c040b18b5e04544204063946207ac54685e9146210bc0ac4019977e2ea45d98bc7184e075c1fb8c3700c60064058412383fe2592080c6c504ed03ae41f893901d503ce38a888681d720fc13083710bc204043bb40c78af6182435d40b38e6e03ca053c32704cd017641e846504c227c44d3805d0f05028e1b88100810f20dc41c86b30b6613cc2628396809b172c0848592801f003c420804d073e0e840018a1b107901360018841001e23540268617018e264c41e404d8006076441e403d8a16163a007c841001e0992011c39d106a072449280a3080a033c22b8179020e084c026400f907a000c1db800e803f0e540d3811d052a0e3445f835f04fa185a007c00f065e008a007c00f10721a7c420400f9082008c01e809d01361ddc001829503aa003c053883f0d6e20e431d8a8d02da2a545518aab1462122419389290fea2ea441b860d14a603b40cc8b6301662d6439481d317660b64420877704ce102c3ce85c100062f9c62a8907003e28fc04340a786b60d5415b4087829a1d3201ec841007a1a7c41c403d97521224546832702da24a41338a950fea102c5ac86a30b82000c41e875315462aac41b8023107205ac31d800f107e1adc61b860d1082309c52980870f121e6c29588cf01da029c249818316c220cc62a803d159e06e40cc8a3f0e5205345568bb50e9a0b6455d83f7057217544af82f30d89021e5d48489151a0c9c0b6892904ce2a543fa840b16b21a8c2e08003107a1d4c5518aab106e008c41c816b0c7620fc00786b70c1a21045298be701da029c249818316c2315401e8acf0372066451f8729029a2ab45da8ac905b2007a007c023065e003a03cc183186e03a40758a81010d018e61b8ba9107e309c1f38761177e2ecc0eb8122801f003c0018841004600f45468acf154620e441b860d14a603b40cc89d5107a2efc5d489c309122a34193816d12522b3c55982dd152a2aac31d8a310f3a17045b180b304ea1a94420869f00060a5441f87890a56233c4b88c5502d630dc41b860d184e294c00a8a3f04a2074c5d981d7178e0fdc03c8c2717521224546832702da24a455982dd152a2aac31d8a310f3a170413a83f710821a7c41f87890a56233c62a816b186e20dc084811f023a22fc0a4839f0eee185c369807300c624d4502857b05722aec0ca87d3024d052642088bf023a20dc0848c2717521224546832702da24a455982dd152a2aac31d8a310f3a170413a83f70806000c34f8295107e233c62a816b186e09f43ee89870c2e1f54369807300c624d4502857b05722aec093819480f3262c2f18227041e085c21084170d8a0d1c2ea8078824f134436c4015820e084c4c5400f80460cbc5f389c309122a34193816d1252000c420883f004600f45678ab305ba2efc41b860d17522a545298839154618ec076816b0d3e2aac51881990f3a2d8c2e086a5016609d44ea897118aa005441e81d30806094451f800f020e1f440dc403d906e172c0ff8021107220642d986370d5214ec0c98295071a0d7c45f86011516216c41e40239082000c41a803d106e057c4d78022807b0e5420e829503f9008e0018841107e20d4202815f020e223406180cf0426049c011852b007a206431b8829052a1b8c1ce83ee807b20dc01e87890b6620643598907052a05f2011c003111a) (ReplayFast.packedGroup 6 0x56c06c82df10a2036c208820d01ba0a8401a89d0826b20f44208289001a297c04e80eb908203ac41e40ef975204645e380ee8203210c406871b049e0b5c37486e70c6103ce06d80dd05c903ae3bb85fa810321041ce84570ad20c0c41e84030202261c3484003907a000c07587128007000c040832f1071020634f8840800720d441e8841073a000c2f0883e800705e441a8841073a20f42f088410b3620d40678003000e02043c4883d1082100c1ce850312261a240c440eb907a0a24420408b9372022a072ca0901e9022e42080b913fd010642080b90c61000e420800302f2166a001c84100060b8c41e80f3131e026c04e81350fe627ac0038841107a0a24489829312dd000e00180410052001a020c841073a000c420811502f229d417d844d029a20f44208289111223d42048a5880070514001400b8016005e075808a8007000c00b8029000d005e420883d106a0a241d78440800704d441a80410006039400b4041906a210441e83af0789005e001869705f620f44208529106e0a24148867d0ce613443c08191107211dc00b817112ae11641d6804081cb1f943f9883d108214a441b87d305120a44083867d0ce60f1427b8a0b087213440724135828e04d40148006826b21041ce8837028e053c0034041800620fc281883709a21a5c3e9883d108214a4144861713820d8c3de8997008215bc13b86750269053e34b82fb107a2104294846709021ab43464147828e21041ce814d108220f408a828905f60fbc1f68409084605e453a846a829b20f4420828907fa07a20a3c14510820e7441e83c510690516420832f0d3e20e201ac91904e22f4c5ea834f178e1d9c01a40ef975203ba0a0caa3107218ec13440f385f603ca09ac22111d504b62d485c682531e6452341278a6a019a065c48900c2196c0658967019900f62bc803c824b0a2c4ee4123828603fa080c3a5060209f207cc52b0f5103460688a1301b103be08080ef01f104665b681ac821f13443aa89f30bf9042e292863302fd04065d4883f138a10f407ccb6d02150106364804081ef093453140f58db223441c840f384fe04b2078c2c5154620e4030811b01122b3c0148a5281d31a8403c810081cb20fc2818363065204d40c740578cfe015c41b402b81d200aa028c4bb00a1038607080e5025103ae24480f702d9039e627865081bf313412440dd989a194206dcc5504bd03663d8827481a7170413a40d18f6220ca066c0e70c9d032e553864e818b0e8c1f74039807220e205ec0f3108502de40b84ee8167069441e40a78c6607ba04fc40b0595024e33d8115051217ea03cc6270cb217fa037c3990289003604d800c80a313140284067897223f2031c6070c161d72030c06702d9010e41b848914aa03dc1d88acf0086184202ec8e1043e0fba02bc6ad0cfa08a202ac84308fe12cc08640518af61ff4493404580aa12fa021cacf05aa17dc51f402b81e2189c0154039845e036201bc0190bc900b641c862710320b1c466402b8b661acc0f940258896053a00ec21301f2024a007c47d0bc9001e0038843107a293400740198dbe1f1c0cb4007801e20f40be800680270e7c2fd4007800e20e40078013107a049c0914013801e001c41c8841022a20d441e802b0b9e009411785930a521b144548217041e0a242018827084610643ea83ab074605ac01b87f916da2d644e18489151a0c9c0aa8a3f021e2a543fa8a4b014e15943518a4d18aa30dc4b88c2706c600641a380bd0e3618d42ea802d0dd21b9c06e82cf0a8619840598165002629545d48bbf137620c448c83f705722aec5e38bb3155a2dd45b089d5003900de0078025106a1fe45b68b59000e1224546832702aa28fc0878a950fea292c05385650d4620f461383ab074620e442087070512100c5268c55104e00ac11781150faa106421188a90b26083c10b852910521b1400ccbe7107205ac1448c3706c60d1c1488517017a2ea41b685d5005a17040e789bb039a20cc06d82bd0776057a003c007004a20f40078841149a100c144801901fa049c31087948033006441e800f0055006641e88410512003c526800710320094241811507c61e5437180190b26034c0378a5e805721044c483aa800f2104007883d004a0a244b88b591386122454680a7064e3154003858b07fe049c32e89d500ce2a54494856500ba1f540158bbf01be20a45f38b6d0c6e1aac294842301fa033c1d0839f073a0e8c14484030c2e048c109867d0cd60a4428b8aa100722ea41b683771556078c11f82d3149617040218819090630dc01b86c513760e5c3b082750b56018a021c12500ad001e0228b591386122454680a7064e28fc08789290aca003c01288350ff22db462a883d00ba0e841cf839d07460a242018819090630dc4b88c27022a185c41388e106120d8c211800705120e7c1d0861706c6100c08a88e107462064232837105ce154c52f8a251396256404f8051149e06ac410882504722274068827705660cfc2d583190bca01cc0cb8934800f2ea400c852907a620a431b88230d3219f401580bd17ce145c3628bbf06da0ddc2ea81e3006e20b42e08043000e01840ca404390620af448c89bb149608fc4ea804280c7309c2ea8a49016d00de5c18a490b1a167436586ed0de61c3413940199752003c41e82890806209c08a8b591386)))) (q (q (ReplayFast.packedGroup 6 0x1640018715102e1b343a887a3106e1f4c2ae816b108220f41448107123a0054009885b00ad016641a8a3f103e2a0c0448acf0c8a060c08c804f05b20b7c4e880e1138a1d345408a4900ba042407a4053800620dc2ae869f1081011e20180470105003655d800c809b000c3d1852b02de1b343918905135e20dc28a883d1082100c40b888901aa238402e84e704da18ac2d882770d4e055c286826f0e01011600184a702ae2b42021c83d10820eac56383a10c2e297a01cc00300da0d4201bc003108611fc4068817107a2104144852b020e28344f6891d10b61f5405e810d13b6137c412882102f600e40588837008a00dc4d08227131500e600188170f361c4442086cd02ae087c3a880ac806f1a2c00140359082045c41e40318eee1c62016c39d0bf500ae001883f10861c5440688171082045441e828910b6043425e85c502f620e448b809d01362104175883c803f20fc350884100061c54406883d08060a0441b8503008e1a4450487dd023a03d400f88bf107a21042018281070a29b415d82570c2d007e00181a10961004e0018841107a205c38a885b03e2122a007c9870bb900361fb800985420a3406f400583b2027404d896e8007000c0048029000d000e0018843001200144208021107218dc40c88370e76003441b86a90fa620f44848a39025e00c2006c0031086210401088390c6e20640ff883d0502263c1c6883f06ca25f445f85fb000e19243ec40098012001441e8841022a16ba004c0050012003441c884111aa20f414081c514360e842fd4009908200140048425107a100c140882680130024006c8410f02042441e8403065e264441a80050502004c4918014801320e441b87d3107e00140018843107a13440038503101a00ac350800d0f121c6c3cf852b00120404410894d1342093409780f703c2006436c85a9021608f4486400d977e2b3c4e1816d09120cd4529801702aa2acc0768837107200ac306811b0f3a2ea441f8b590306034c0018c2709a225c44ea816b15461f4c41e8841080600141408be7003e003416f8c37147e0d5c0a180ff178e0a0c4e882a105a200d41198059001e1b64016403585420b4441b84d1107e01dc016c0d901b627142088bd317aa0d3c106876712960372015c8351082041c109883d02d6262a007ca09009a026c3bb400d9082041c0dc83f30026027404d823314fa01d2002c005106e001c01480031086003442081150056003c3138819108220f4406871b051203ba015c005106e210408a8135000a20dc420883d01c630dc08a800305122f9c4e18a55001627544b880ed0196001c0148acf1566027c2018c27177e20fc5d4801316b20eac41383a10846185c2c98517045a04dc1b683770bce299c0218034801f20fc232883d04c2210408a82890756028c095843f06121ddc19d833f03ca0162006c005106e20e4117816b1082045441e8007080602fc01481a7041214240ce81a3073e0a8a002c00710820014083800d10690016002800d8006210c14b800d13721a84007883d04c2210420187d309a214ac0e8827304f617c408984f9005602fc25680a11096160404789a90df61db405d402b90860a5c4dc87d309a2074413984f9014e09ec3cf86a1107a210420181110a5620f41308841080602844258a770119001641a800d001e000c41e84d10a561e7c0168835019e20f44208403015e030c4c8800f08ca0984006800310720014015402d8ae6178406083a3006d00ae2f083bf07421ddc03f81a9032500160b588430fa600242958835019e084c41e8841080602bc4c884650a061e240808289104203ac0938069000a06ca006c00f108220f414482e706e205240068125005611943bb825d12dd00ae41e8841001e134452f852d051205243d383710fa6140c01586a10806098409a85531396212c084810714ee181436f402b9082003c41a81070269003e00384d1107e1f4c0018843108220f4281880d00561e2438d81010a5600240e88289049a1d0441081270d420a5c4dc80f9126a018c1398631005a01e42d185a9003204f4085816b095217e403e803900a60f8c007402b92e220f44208403107e1f4c0018843051203cc306829716b200ac0018843052e1a84420883d051220fc406850303fe172c294836300ce25e401480f501ed00ae0308819065e00ac08a816707c602a2030c06f186e2f9c4ea89c30912018432d843b107205ac0a08aa310822ea40018bbf107a2b3c559809f002a28fc078815b01a6039c1ab8a53022a2b1c05f81a70a11004e42080131079049e41e8841080620d40838213019e030c4c281310c96191c2bc86df003208ec09640159082005441e40f3908220f4201883f106a26440838213019e03cc4f48923131503ce4208835020e20f414485030d2e07fc1b1898481df1f642fd40e1850a0382074c789024d037e06e80df0559038606c80ef07be30da05dc841107a0a241b889cb09e102a60708a170e0a03a2037c83d1082100c41c8289072a0e6423d81330fba047c08e8987117e0f5c1ea8415030201bc26d807b0662071c05483770e7a02ec4bb4037908603cc2d987d3103226d4405857f0afa1a0c01b40f38d6a135a004c815001103be15380f281cf2ea408c8bc70506274429980ef01b32afc42a80db082208340738c27125900d65b68a4b0fda) (ReplayFast.packedGroup 6 0x20dc3e9800514121d7c07a8834802f038c0044013908220f414480170026210c232883d04c2210400180b7003200340214019906e006400240178012045400b802a802720f400683711082000c144817905e20e743da832b06d1001641e82611082100c00287d306e20a2400186cd0f46134401e8012803320f442084030fa6000c366828680271be4363870e801b0034009800d107a210414487130011004e0158008801b14ac006883d002600640098003001a1e643668841107a1f3c1ce8a0c8033210c060801e802700344208837003200344208837000a000c00d80b9007e0104109801302f224544b6823310720d9c23f84dc8037210413240198032084c4ad80248027003400e80131071003600d883d04c2210420180030f321b34006839503be0f343e787dc801b006c0068843003f0014001847f0089003641a801b000a000c420883d073a100c130800d0b4a2102006c839020a022c1d3800d051e116a00dc837003e009441e8841003620dc08a895b02d602fc515819d13260e7c30b4025907a000c4208005108600fc3918115107204142ab882510420a24026401f908220dc08a883d051200d200dc8370032210441b8115000a000c3cc86cd107a0e742018aa911ba1bdc16d806c8033000c420883d108618b4049401380061e6c420883d0072045410c400d908220f41ce801705ea0032002c0131082235441e82810009004e3fc8008801b0f2c421400b80160034009832f1082041c10d883d07e20f141de89aa80270034005832f10690036009800d00d620f2006c00d04a620e2006c83d001620dc009800d106a210404c82891196210400b811f023a0c1a009c83d002620fc00688430c5a210404c81390ffd004e0068841001620dc421883d05120a4446588671069003600688430026204200bc02d1081004e420811f1072003442181850092217c35e400d9082026400687ff1079003641c8099001a08542ee400d907a0de441c804b062a002c41b884101320e2c41a82970212047c08e88bf00aa0dac4ac838f0fa61344012883f101a100c00688370fa603d45e98bd5032a118c18f83210ece182400c810f04f600c40c0400d801a06141ce8017147611dc22488e9109a02ac2a4826304ae261c251827b00f601cc00c815703361d9c39f400d908220f41bc883900960c5404c838b106a002c41b810900aa1f4c07a8acf14a628fc191860d13a60cb45598bbf16da2d644ea8013004a20fc19a86a314a21fb45d4815b01a222fc613800d1082100c41b82970fa613440e8853f023e042441c839504d61f744c3818107ae09ec00f80510031003661b829709a2074429f836b0f4e003442084030e36311462387cb0d42267436f89cb0ab500360058acf1072210404c838b13aa004c5298a3f064620dc41a860d13a60cb4559815b16da1fb4027800d00362a4a027c00b159e20e44208099071627540098b6d0fda20dc2688a53147e0c8c41a860d13a60cb4559815b001a2f1c5488b8300a6052a012c099108220f41bc805510720c5400588370fa613440e8838b106a22fc1b587a700be261c0128057101a032443a86cf009e1faa02bc839062a009441e884100be261c0058099071620dc41a837900aa1f4c26881d1117e0dac3d380c910ea097436787eb08d2013a029c23312b9013e503877d00a5009641e884100be261c12a809906f222fc1b5838f12b2047408f818508ee1af44748057060a00943ee87e308a22792025c83d009e012c4208099009e0de402a404b90820a542fd83a10bc60de404c851f00960e4a02bc3eb004a1b6a027c00b106e20e44208099071620d414b8129102e1c8c568877d0dce055c41e8631009e1c9441f807302c2263202ac2950bad014e3188052806f1e7c41b84d1156a25cc364853f006d014e14b84eb05ad01461198014809f12741394037898201dc0a5402994ee152200fc07b085100663cf883709a20a5c3e986d902ae074437b82fd0b6d005e1c4840f061d004e55188390026040a00ac79f0ad5004e06b8a53106e20d451f860d137a2a12005c84100161c9c41c400b862e210c005883f101a210441e828907c626d44a2400d84e20032005c00b0e4e2102005c8410016251441e400b908220e418b8241022a210c014883d04c2026417383ab05120e8c5128309136a0e3c234880d04221dc2004c8370012002c41f878900061c44421880d03da140c126884300061c443c485030a5611fc01b883501d222ec07c893500aa155c2d485a30c86208441280190b8d002e00188370aba02040018837001214ac3cd803d107e1e2441e88410e220a2428186cd0fa6134402d800b106a1a844888403073a0392005c841020e07c2004c83d1082100c613883f00a6210c40680030e2a205c1448be70d6e140c5d489c314a6002c00b816d106e275407689710aba05ac31d8013025e30dc00480031086205c00a888d0b89002641a8a3f0d421834066818d16b2007c2b2823f07461f6435184bd0a46190c33b8aa30a02046c1ab81830246013c16c82df13a200241d985d509760144063854f070a1f8a009c003106e157431d897114a603b44ea883d1082100c613883f00a6210c4068715102e0a245f386b71752270c005801702da2db436687d3135e1e8c2688b590ea22a8c0aa86f90aca21b440981db0d46)) (q (ReplayFast.packedGroup 5 0x3c1978834803700141c4801a8027001410a8175023a080a006c841000e003441a80128037118410e400d800a20fc2328071001a20fc130883c8027006c009401982d625b4420400b803e2102001c00b0005004e4218841004a00140138541107a0de43cf80190e4e20dc2e586ad0fa61344010801d0e16004c28986c914ee091c3b6815300b6154c12586f08033006400d88390f2a0e8c01280270056003c002402b906e172c2f8883d008e061a013c83d128a0012012c289107900660028841105202643ff883c802724840094011840e21cc08e86be801f003c41c8726801f006440c801b022a003c17f835906b60be40128019022a20a42c987030bc604fc008883c804b00ac012400f803204540138829137e02640ba81770b261e2c2f1813f001e004441e400f937e05dc0ba878b0eee003a013c115004e0a2441e40278132006441e82a508061c6c3108026805720f420186208033210c41e82890e25003e0fb88888013085400740078012001c0028019000e0014083899502ea05dc3c58099127e007c3818955027e162c41e4019906e041c4ca817502ee1e2c00d884313de20e440c809914de10144f4860115b203140434009800e0014083899502ea05dc3c584050265001e0028099000a088c01683f1010a20f401d83790056006c42188290746006441c8009106e1ab42a087b7062a160405a8065000e0f42016c315107a2832015c02b02ba1dd43bc876f001220dc00286ad005a1c6c395883f116a05a43e980a4805b210c00d402b8012089441b4009801203f40194009800a002441c885f005a02cc3344009800a00bc016802b001100be414871b0036006449b866c805b006c002829d005e150407d879f09a609e441488190c6e1aac2b985130a1e00b425986e2805b00b441f402f8e4e20e2016c375012e00bc111807102e500ae00282ff06b20bec42188290cda006441c8726800f20f420682890f3e00144f7837900761504155802b057e033c3ea84d10d5a001c53b819f01fa04ec48f402b906e1c9a013c843103200963d780190cad008e08485cb0405007e1cf893c802f007c00b80270a7d007e2a285410569007641b87d309a21ab4448881e80372104002800b0036008c34f832f1071006e1ce83ab107900664218819101d005e2a28541040d004e0ab8036801b20fc1ba830c8013002c41f818b02a2096449140078b96176c2134005800e000e006883f000a14b400188410a52149c3d18009022a00ac2c98505046620e44a4881d0a2a048447685b10b560ba2006c0050a5a210441e800d14bd0016420883d0026005c0098841107a0a24201839501c6) (q (ReplayFast.packedGroup 2 0x25ba000c0050132001c002800d0026002c41a8841073e000410a8019106e13443cf816b040e008c11987d3002e00540fb87630fba20f412b800e8027001400688410132004c3c58005000e00340018215013205ac10380650eb206dc1ac8638801f0b0c01440079082001400389451079001e0028839000e) (ReplayFast.packedGroup 1 0x140008841128a20f2000c83d000e00140068003042a2104005816b0002004400480650eb2100c00d823100260de424c400b800a000400980950122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000900000000000a000000004000020088000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000900000000000a000000004000020088000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000900000000000a000000004000020088000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 87, 91, 101, 122, 157, 159, 204, 207, 228, 231, 234] 0x4900000900000000000a000000004000020088000000820000040000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
