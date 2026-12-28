import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15369f28e)) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822c456891) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1538f6)) (leaf 0x7506a)) (.fork (leaf 0x17627c4d893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xce595242)) (.fork (leaf 0x1b6334658c3) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x165ec4586)) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2744888d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbf57723a)) (.fork (leaf 0x17a2ec5689d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134838))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b1360)) (.fork (leaf 0x1be3646b897) (leaf 0x142e7e284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 52 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 51 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 107 [108, 111, 75] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15e6b5568)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x20220430841) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb6565234)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x122e3e272)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15787e)) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246)) (.fork (leaf 0x1e6354698c3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x150870)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc6d8623e)) (.fork (leaf 0x1ca334648c5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xe25bd24e)) (.fork (leaf 0x1be36c6985b) (leaf 0x149e8c288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 49 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 105 [106, 97, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 109 [111, 105, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x149862)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb255d2b8)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1558fa)) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd1d9c336)) (.fork (leaf 0x1a233464851) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16bed029c)) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc357f23c)) (.fork (leaf 0x17e2ec5783f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xdf5b736c)) (.fork (leaf 0x1b235c6a8c9) (leaf 0x146685508))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 53 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 108 [107, 106, 100] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1626bd296)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba56d236)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x126645274)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2b9)) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd95ab248)) (.fork (leaf 0x1e635c69853) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x176ee65ca)) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xca58d240)) (.fork (leaf 0x1a232463889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1288a0)) (.fork (leaf 0x3786e0db1a43284d05a) (leaf 0x14d693524))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 7 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(start h 4 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 105 [107, 121, 41] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 56 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 77, 45] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1488e0)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1762d459893) (leaf 0x138840)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1548f8)) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122894)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1696cb29a)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc157b2f4)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a453889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b3364)) (.fork (leaf 0x3d86f0d81ae3484b056) (leaf 0x145683286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 59 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 52 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩,⟨(low h 107 [108, 105, 111, 123, 75, 43] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14b8e6)) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8569236)) (.fork (leaf 0x1722dc54839) (leaf 0x124e42274)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18ff1862e)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844f821) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898)) (.fork (leaf 0x1b635c69893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x173ee02a0)) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc8589310)) (.fork (leaf 0x1ce35c648c7) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x115623444))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe3dc024e)) (.fork (leaf 0x3e86f0db1a43284d05a) (leaf 0x14c691520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 105 [107, 109, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 55 7 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩,⟨(low h 109 [111, 105, 101, 125, 77, 45] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15b6af292)) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb4561234)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1398c2)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x15687c)) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x123896)) (.fork (leaf 0x1ae35469853) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14f8ee)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625c49883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc4d82302)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe05b9370)) (.fork (leaf 0x1c23646b859) (leaf 0x148e8a288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 105 [106, 107, 41] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 108 [107, 112, 44] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x164ec2298)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbd5732e4)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x128649276)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x63e)) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdb5af24a)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1528f4)) (leaf 0x5b036)) (.fork (leaf 0x1722844c889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x121812)) (.fork (leaf 0x1d232462889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xe6dc6250)) (.fork (leaf 0x1ba36c6a8cd) (leaf 0x15069928c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 51 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(finish h)⟩,(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 110 [109, 106, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1546a128e)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e6f52a6)) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d88b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcf597242)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1686c929a)) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc05792f0)) (.fork (leaf 0x1822fc5d8af) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc53827) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb2362)) (.fork (leaf 0x3d86f0d81ae3184b056) (leaf 0x143856))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 58 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 52 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 107 [108, 111, 99, 123, 75, 43] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15eeb656a)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x18622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x13a844)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x18bf102ae)) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4c821) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348)) (.fork (leaf 0x1b635c698c3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x172ede2a0)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10e195) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (.fork (leaf 0x1ca354668c5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe37a)) (.fork (leaf 0x1b634c4d85b) (leaf 0x14585a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 49 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 105 [107, 109, 97] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 55 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 109 [105, 77, 45] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15a6ad292)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb355f2bc)) (.fork (leaf 0x1e62ec598a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1857032aa)) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x107607262))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd2d9e33a)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16ced229c)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16228448889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc3d802fe)) (.fork (leaf 0x17e2dc5789f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b4558a3) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xdfdb836e)) (.fork (leaf 0x1b235c6a899) (leaf 0x1448d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 53 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14c868)) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbc5712e0)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x13b846)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2bd)) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12581a)) (.fork (leaf 0x1b235462895) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1776e75cc)) (leaf 0x4f01e)) (.fork (leaf 0x10d197) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xcb58f240)) (.fork (leaf 0x1d232463889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe65c5250)) (.fork (leaf 0x3e86f0dc1b63486509a) (leaf 0x1468dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 106 [108, 98, 74] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 56 7 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 125, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1576a7290)) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb155b2b4)) (.fork (leaf 0x1762dc598a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x181efc2a8)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd159b244)) (.fork (leaf 0x370680cd1943104604c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14e86c)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e88c)) (.fork (leaf 0x17e2ec5789f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22c454889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xdedb624c)) (.fork (leaf 0x3d86f0d81ae34863056) (leaf 0x145e84506))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 59 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 70, 38] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 3 (by decide))⟩,⟨(low h 107 [108, 105, 111, 99, 123, 43] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x161ebc296)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (.fork (leaf 0x17a2ec5989b) (leaf 0x125643484)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2b5)) (leaf 0x7a0d416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd85a9248)) (.fork (leaf 0x1e635c698c3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1518f2)) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x120890)) (.fork (leaf 0x1ce35c63847) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e29c4782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe45c124e)) (.fork (leaf 0x3e86f0dc1b63284d05a) (leaf 0x14ce92522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(start h 2 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 105 [107, 97, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 56 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 99 [107, 115, 35] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 109 [110, 111, 101, 125, 77, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15deb4294)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5563234)) (.fork (leaf 0x16e2cc4b837) (leaf 0x121e3c272)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1887092ac)) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd4da2246)) (.fork (leaf 0x1e636c6a8d3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x16fed829e)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a62cc49883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11f88e)) (.fork (leaf 0x1ca334628c3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba372)) (.fork (leaf 0x1f23646b859) (leaf 0x14968b288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 105 [106, 109, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 54 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 108 [107, 124, 44] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1656c3584)) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (.fork (leaf 0x1822f45d8ad) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdbdb035e)) (.fork (leaf 0x3d06e0d81aa34862054) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17aeee2a4)) (leaf 0x6a054)) (.fork (leaf 0x17627c4e89b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcd593242)) (.fork (leaf 0x1d236464889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc56891) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c)) (.fork (leaf 0x1ba36c6689d) (leaf 0x14785e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 4 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 42] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x153ea028e)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1942a835) (leaf 0x129822))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e22c456891) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x17def42a6)) (leaf 0x79072)) (.fork (leaf 0x1b627c4d893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xced96242)) (.fork (leaf 0x1b63346588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14d8ea)) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44888d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbfd782ee)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc53827) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdcdb224a)) (.fork (leaf 0x3d86f0d71a43184b056) (leaf 0x142e7e4fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩,⟨(low h 107 [105, 111, 99, 123, 75, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15eeb6294)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6d66234)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x12363f272)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1578fe)) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346)) (.fork (leaf 0x1e635469893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1508f0)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758723e)) (.fork (leaf 0x1ca354648c5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e)) (.fork (leaf 0x1b634c6585b) (leaf 0x149e8c516))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 49 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 105 [106, 121, 73] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 109 [105, 101, 45] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1498e2)) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc59833) (leaf 0x11f637270)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x184f022aa)) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4d897) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd259d338)) (.fork (leaf 0x1a233448851) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16c6d129c)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14224447889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc357f2fc)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb824c)) (.fork (leaf 0x1f23646b8d5) (leaf 0x144858))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 108 [107, 106, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1626bd578)) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbbd702de)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x126e46274)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2bb)) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248)) (.fork (leaf 0x1e636c698c3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1776e72a2)) (leaf 0x87)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcad8e240)) (.fork (leaf 0x1b232463889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe5dc4250)) (.fork (leaf 0x3e86f0dc1b63486505a) (leaf 0x14685c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 50 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(start h 5 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 105 [109, 97, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 3 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 125, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x156ea6290)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1388c0)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1816fb2a8)) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d81b) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd0d9a244)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1696cb594)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11e80c)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622a452889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12689c)) (.fork (leaf 0x3786c0d71a43184b056) (leaf 0x145e84286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 59 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(low h 107 [108, 105, 111, 99, 75, 43] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb296)) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb8d6a236)) (.fork (leaf 0x1722dc4c839) (leaf 0x125643274)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2b3)) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f821) (leaf 0x133836))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd7da8248)) (.fork (leaf 0x1b635c69853) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x151872)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x120810)) (.fork (leaf 0x1ce35c638c3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13683c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe3dc037e)) (.fork (leaf 0x3e86e0db1a43284d05a) (leaf 0x14ce9228a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 105 [107, 109, 41] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩,⟨(low h 109 [110, 105, 101, 125, 77, 45] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14a8e4)) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb4d62234)) (.fork (leaf 0x1722dc598a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1568fc)) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd45a1246)) (.fork (leaf 0x1b6354698c3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x16f6d729e)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11f80e)) (.fork (leaf 0x1aa334628c3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c)) (.fork (leaf 0x1b235c64859) (leaf 0x148e8a512))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 105 [106, 109, 97] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 54 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 108 [107, 100, 44] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1656c3298)) (leaf 0x1e23bc738af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xdbdb024a)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a6ed2a4)) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x121892)) (.fork (leaf 0x1d234464889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xe6dc638a)) (.fork (leaf 0x1fa3746d8cd) (leaf 0x150e9a28c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 51 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 12 4 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 5 (by decide))⟩,⟨(up h 110 [109, 102, 126] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x148860)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1762d4598a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x154878)) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x131832))) (.fork (.fork (leaf 0xe619431823) (leaf 0x122814)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x168eca29a)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1822fc5d89f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde19c27847)) (.fork (leaf 0x1622a453889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdd5b324a)) (.fork (leaf 0x3d86c0d71a43184b056) (leaf 0x144e82286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 52 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩,⟨(low h 107 [108, 105, 99, 123, 75, 43] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14b866)) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb7d68236)) (.fork (leaf 0x1722dc5a839) (leaf 0x13a8c4)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x18c7112ae)) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818)) (.fork (leaf 0x1e636c6b8d3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1736df2a0)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc7d8830e)) (.fork (leaf 0x1aa33462845) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf24e)) (.fork (leaf 0x1b632c4d85b) (leaf 0x14c69128a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 55 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 109 [101, 77, 45] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15aeae292)) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11a804)) (.fork (leaf 0x1e62ec59893) (leaf 0x139842)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x185703604)) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x123816)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14f86e)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc4581300)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45588b) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe05b924c)) (.fork (leaf 0x1b235c6a859) (leaf 0x148689288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c8e8)) (leaf 0x1da394668ad)) (.fork (leaf 0x11e23445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbcd722e2)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x13b8c6)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2bf)) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12589a)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x152874)) (leaf 0x5602c)) (.fork (leaf 0x1b22644a889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcbd9031e)) (.fork (leaf 0x1b232462889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xe65c5388)) (.fork (leaf 0x1c23746d8cd) (leaf 0x14fe9828c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 110 [109, 112, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x157ea8290)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1762dc59893) (leaf 0x11e635270)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15587a)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c244)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14e8ec)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc2d7e23c)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x20238440861)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdf5b724c)) (.fork (leaf 0x1c23646b8d5) (leaf 0x146685286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 108 [107, 106, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x161ebc576)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb9d6c236)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x125e44274)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2b7)) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd8daa248)) (.fork (leaf 0x1e635c69893) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x176ee62a2)) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc9d8c240)) (.fork (leaf 0x19231c62889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x128820)) (.fork (leaf 0x3e86f0dc1b63484d05a) (leaf 0x14d69328a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 50 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 105 [107, 121, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 56 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(low h 109 [110, 111, 105, 125, 77, 45] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15e6b5294)) (leaf 0x1e639c718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb5d64234)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x12263d272)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x188f0a2ac)) (leaf 0x19222424809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd55a3246)) (.fork (leaf 0x1b635469893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1706d929e)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc658523e)) (.fork (leaf 0x1aa334648c5) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12781e)) (.fork (leaf 0x1b235c4c859) (leaf 0x14968b514))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 105 [106, 109, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 54 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 108 [107, 76, 44] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x165ec4298)) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11d88a)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdc5b124a)) (.fork (leaf 0x1b235c69897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x153876)) (leaf 0x73066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcdd94242)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc56831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe7dc8250)) (.fork (leaf 0x1ba36c6685d) (leaf 0x1478de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 107 [108, 105, 75] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 110 [109, 102, 46] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3640614a5183a605fc0cc4a4f8322063c4a14a4d839e075c2464a4b87220e4c4a44a4988fa0d941fc839d08a62912523c481022e11ea522c3b708f9290e06b89469483010c02f4a3f81ce0cc251ec835085620da51dc0c10946031251cc1d5090128de08b81c4946b12040e384c9038128ce1818301091d28c616a8315066128be187830d145b0e044a24a2b87660e041f54a238682288a4f6c87710f227b422c847c94530d2c1888334944f11fc0ed81c4944b0f7c1ed894894470b4413e834d0665288608f847a943f19dc3464a1d8d82036c3614a1b879a13941e34a1985a20ce250bc481031228560ed8a0a94270ef423e4a1182fa2772507c1b50919283624081bf09a2070a4c5c1df1315282e0df848092bf21844af8862941320d441b8433086a2522503c40b13a52816138847494071eb43e04a01900e257440449fd910627f24ffc17d03cd27ae4f5888c93fb27ac44549f193e211f24fdc1ef097a07924fbc9f7053927e649e893f070927de270829e925f11dc171892f05c127d60fd81ea93e7120c10789dc93cf118c4f349f1828a13140a349ef906a06bc41b49ed90ee081443c49eb910e258444449e9862e0c544a249e785820c7a4f2c3af075a25124f1c36d08fd2786494894893bf0674262819e93bb120c05a89dc927724ec23e49dd83ee07b24edc34d066527660f4848293af0f0c49b83c893ab0dac1e149d3879613fc1e449d1883a107c4a249cf8312273610781e4939708442338478938f0f444e349c9827604f44a1493b92760eec4e3c3d51291271617b84ef05e124ee23e83b712760eea4e1c139026a250a4e0c8a9117125de4bb8722937f25dc39049bd92ee1c7a4ddc9770e3926e64bb871a92ff25fc31d49b792fe18e24dac97f0c6d26ce4bf8634936325fc319496f92de18b24d7c96f0c5526b64b78628935725bc31349a992de18924b9c9730c1d269e4b9860c934b25cc30549a392e618224d0c9730c0d267e4c485fe933b25d42d8499b92ea16ba4ccc9750b59265e4ba85aa932b26042c7497b92f615fa4c9c97b0af925f64be857092e325f42b749858ac226144b88552932326142a7498f88e609ca4c6c46f04c5262e0ed81e108fe245e15d82f492db0be415982e692cf0d84213837e92d31cd41b6873692ef1c5c4a8871892e7180c4a7860492df1884311896b85860b1423c808908fd25e630884af0c2525fe31789570c6124562f885ef0956172a4c4c9890bbe17b24c4c989122a25d42d989830b4a25fc2ca897b0b0a25e44b5896f12e625dc4b48967116e22d428a496792ce148a4b4c9690a6125de4bb853a92e725cc2a4496f92de15624b5c96b0ad125e64bc8576922b25d44c1898112f625f42e385c90b6e16c42d085a30b3216442bf8571122a25c44b685510aa615342a089170a7d24562b089150ab926264ba89831302176c2ee85cb130e170c2d885a30b1e161c2528588930f172c2da84a90b6d26164c2853d129614fa4c2c96d0a81245614a847492eb169c4aa85a8930726044bf8592930326044c1897512e225b42b185650aba15442a9854d0a82245429f498392fa15ca4c0c97b0b0125fe4bf897d12f215d24bfc97b0b0525f62b589530ad925ee2bc894d0af525e64b589750acd25ae4b7896b0aad25be4b9896f0a8d25ce4bb89730a7125de4bb8979116a22cc289497992ce14824bbc9690a5d25d64b589710aa925ae4b7896b0a8925be4b9896f0a6d25ce4b98975116622c4288497592ce147a4b9c9690a5925c64b5896d0a8525ae4b7896b0a6925be4b78971116222bc287497192ce14724b7c9690a5525b64b5853312da25bc45688ab0a1525be4b3851892db25a4293496b92d625b445788ad0a1925b64b3851a92d714a44b4c4710a49259e236851692cb002426e800a92c7002426d800a92c3002426c800a92bf002426b800a92bb0024267800a92b70024261800a92b3001424f800692af001424e800692ab001424d800692a7001424c800692a3000424b8002929f000424a8002929b00042498002929700042488002929311cc237848a928f11c42368488928b11bc2398486928711b4238848492830df4003493f86f6001a49ec379000d24ee1bb800692730dd4003493786e6001a49ac371000d24ce1b7800692630b34003492f8596001a496c2c9000d24ae1638006925309ec003492784f2001a492c277000d248e12e80029243096c001491f84b2000a48ec257000d246e12a80069233094c00349178472000a48ac2370005244e00382350009244600382330009243e003823100092436003822f0009242e003822d00092426001822b0001241e00182290001241600182270001240e0018225000124060018223000123fe0048221001523f6086800491f7042c00248f98212001247bc107000923d6082800491e7040c00248f181e20002477c0ef001123b6046800491d7022c00248e980de0002473c05300092396028800491c7013c00248e1809a001246fc04b00092376024800491b7011c00248d9806e001246bc03500092356019800491a7009400048d180460002467c02100012336002801f000d232e002801d000d2326002801b000d231e0028019000d23160028017000d230e0028015000d23060008013000522fe0008011000522f6000800f000522ee000800d0005) (ReplayFast.packedGroup 6 0x1f8a5a2c7cf0fc52d0e3e887e096831f3c3f04b3f8f5a1f0a59ec7af0f852cee3c1879896731e143cd4b3793461dba4bbc6e712ed2cd6374897696671afc3694b318d7a1b4a597c6bf0da92cb634a86a694f329e43424b2b94f21a0a4ccc5e31361269e4d389990b79269e2dc85d0938322444e049a5911e27024d7c891112926de447889496532ca4336497d965219aa53ccb2914f219ba4d9c9b30ca92ca6594897d136e26bc4d289a70c392ca64d98658964f26cc32b49c1912627024f5c88513d527b643a89ec964b21cc4f64a9790e22a5a591c86f152d257e425895e94e321244af4991908e26424b8c84512e1264e3fd899294d71fe45354a018fee28045388800940328044054b218f422c7e3c58a898eea25a6539876093471ccc4d149ab8e6226aa4d6c72f135929d639589b494e726e45398a750e5225a439c4a7594ea1d1a539ca730ea925de37c8976937f1bdc4df49bd8dea26f24adc6f1137526e658e89b912b61bbc54486fe92b7256c3864b1d8db22c6e3628b198d5e2c5e34c8b158d1629de33a89a18cc226a6534864e936317d45334a6994de29a44d889a90c2a17cc4d04a6994d21902537c5e1132b16e42e649978a9a265a536c54b132d27064e08a6d132a227a536ca6d114d27064e08a6f132a2272537ca6d1149257e4af885f14de21524afc95f10d126464c8885d14de214a4c8c95f10cd25c64b8885b14de21424b8c95f10c9264e4c98a711009264e500880e94d729ac538880294d7280440649a3934629ac4b4874094d729d43a749a394e61d724d5c9ab134625a439f49a394ea1d324d5ca730eb526b64d689ab12d21cf24d5ca750e9526b65398758936b26d44d689690e7526b653a8748936b29cc3ab497792ee26d45448706936b256c38a49bf937e26d45448704936b256c38949bd937a26d45448702936b256c38849bb937626d45448700936b256c38749b3936626d44d28619135926ce534864494cf299c4d989ab1346185a533ca690c85265e4cb8a6714d6264c4b8899114ed2c4e42b8a7d10b12a4e0b4847d08a62a4a531c2f914c52c464a6803b007127e61a68a8094cb11dc17e8a6492db25b423b496792b2259a4e7c9cf090529ee49e893f14f627e24b2c1dd12ca05dc10c821e961f0fac27483f2961b255c0d68081015601e40474b0b88ee028c25680a49613120c0f684cd03d125564aa8054960f07b42414b0583de120a581c1a108fd2c06191847895ff0c9423c4afd864211e257dc2e908ed2be60a1847c95ef25441ac4af5884a11fa579c42108fd2bc64ac837e95df108c23f496392c60872576c3b908f9263e502898e95d725440794ae9877611f2573c95d08212b964a7807095c7050423e4ae1828a11f256fc957059d2b764a5802695b706a423f4ad9834e11fa56bc1a508fd2b56052847695a7029c23b4ad183821202567c1c509012b364a782ac959707242404ac985ca11da563c2e708ed2b1617084769587048c23d4ac1823a11ea55fc96508d52af62238482957711342414ab98896120a55bc44909052ad60f3848295670a7423a4ab1929a097a557c2a108e92ab614c847495570a6c23a4a7b8a020e2a4bdc02d048e11da4d2c9a512f617e42fd891508ea177c2f185cf14f616d414585b692f7177c4bd4aa98fa628943ea4aa7866213cc19a4aa5814211da551c10f022a250a550c3e90a020fba54fc67105fe19ca54ec1811285245e17c89169537271449582fd12912a6624081c70996071253bca770abd25ee4bd85e693db27b443e4a9793da21ea535ca6b0b15299e533859a952b030c25880c6952711f40b6836507792a4636083270d852a3e3e983d70fa92a36523811107d52a2e1a6824d05ed2a2637e83510df52a1e36786d10d821b0c35a84c10d592a1618f847895070d341974a8185120cba53fc33f066129f60f0847a930b021c0d3499f939207c24c3c3d3079e123a4e6c9cd090525d60ef80930395260e11f8386930309bc14c49fb93f6120a4c4c07f1475266e0a683d708f92676128812108f525ce0d1847e92df252c11d497f873e0e6c4a249798f0e04cc3c44a7994f225e44bf896f134e187c4b9899d133626244c0898312ea17fc3008987133e16d42f7805b0b0d267e2c785a3133e16dc2f88599052611d24cfc5b10b3e16bc2e285d70bbe17a24cdc99b0b7e267c48a85d2933b267c48a899d0bae17ac4c4860092f329a43244a798cba196c53c864b12f2193253cc9a70c3626bc4db897d94d2191a4d3c9a712fa25ec2f58a79133a17624bec5fd12f6177c2f3497b94f217542e9898714f726642dd4a799332266c2e04999933229e453d897b12fa29dc4c24a7b94d6163253cca670b3929de23a855d04a2156a4adc70912b61c2a53ac74312b21d12539c751148e1d4a538c7ff081a1ff2537c84d1472213a4f6c9ed10f207e443b49ed93da120a4cac89912c6226a536c8a112ca228a4cec99b0b8a267453389830b41266e4cd8a6d14d62652536ca670b3d29ae2c380450b1129a631e8a690c7a0b6431f4a6988ee18fc04c848092d311ec39b873512d2040423f4a678b2e28142cc4a6584820ba2531c2bb05e529861c4838f048624cc4a44a5f880610042474a5d906a06cc41b492b85de24ac1784a5b83d6120a52cc4750512295e1a6829894ab0b8c23b4a5383fa)) (q (ReplayFast.packedGroup 6 0x23965f487e71401239e60c832e951b0fe454648e391c6239c06148df91be23940614baf85fa2eba60cc30f061a251260bc7d3029e1f5260ac33309f60cc25c6c7cb171a29aa609c9ef141211fa607c787181e1e22608c7890f0e04b423d4c0f826211ea606c2d106920cda516c38314592bfe57f84ed16012f3e3de8b4313da2d2c5a78b5513d62f3c4fe8b23132220ec416881f17ce29ac3f587dd0f8a1f2a470c0bf11c20312605c4790d562a44604c6b50d952e263e58bcf0fba27f43f58b2314d626445f38b88948703545214ad9826e07ec0f84b03960623d456c4a4182d201645204c078906083c05a8b0893cf279c23c4c05874a0ea44a249e38512278a5d8c1d117612a1e3688a870d561ad24f1c3a708162a824fbc9f708e9283e07389da94bb20d441b8a5d141d2d265a489e2969b27445a64bfb835e06dc23f894708662fea601c7dd10761fac4168a6b18032f9c40f4a2b94560fac1c189e89493010c5244bff84c225225fec28f051a2512534c043008a29a247bc8f70256251a579c34b15092bd623f8af509de2bca5fdc95312912fe61b58af697ef038c05f4bf580ea06625f9c30b067e2a9a5f8c0e7017d2fbe16889da97db0e0457b4a7388be11745394beb88262d3622e844e93530d244d44a7388fe2b9423c4b27851611d2475c0bf11d6030a4ffc48303ea27fa5a4c10108f52e6e2ef89a695db07ec57c49db8512276a5dec47d177a2bb2589cb13173526de58989b694e32c4c53849ed93da2d224b8cb1312e128064f68a0097332e64593495b972a256a4d6cb95135926ae5ca89aa966f2e5459b497d973225f24d9cb9913652ca65cc8b2894db29b45ca8b9914e61f1a53bcb9914da29da58cca6d17322c6436d49a1973229b44d049b1973229b44d849a7973229b44d34b2d96562cb25aacb1316a9257e589895e964b2c4c5924991962626425e8cbd116992d2e5e88b4a94d727b4535499393da1fc44c94be997a220525f3cbd1102d235e1b380f908f92b960428ae4954b2a9446b8ad294ab28743674a6588ee299412082fd14a92ba657684fd15d12f961d083a312892f8e47c894697c311dc57d8a5589d629525efc48103be02745054bdd88fa010c1018ae294530c44514834b09e20cba5edca6d173226c454f8a1e97b300fc06b80c694cf080c5334bd78ef61d7c3b34a798f261d7c4dc4bcd93d62c8c4fe8bce97ab2bf427a8a8496572e645958bd50cbe2f4c5e68a7897ab25f453c4bd39262192a5e8c4811022060c4094b998c2201fc3094b13962612025cacb95173211f25e7c89713812f364d98b2897970a1c1278b6c9793076c5814bc788ee00a40e9807d15492f16141828712892f0e22f846716092b760148adc97830ffc0b483f0977f2acc48c8aac977b138c5094bbb83e607c25dcc1d315a12ede4768946976b04a44a34bb3841e07c24b6c47705f20acc4b684df15f52ec60e6848c975f0be44a44997907620f44f788271055299e0218ba0922b2a7c33d49a7934e24545334a6d94da25ec4cb4bad8f222eae3b3877a91ab018c46a805e926319c4057867293a7271c50d89d306d2099c4a44aef85762bbc49882f492e711fc4b984c715b12ea61ea826707912e9e40e882a974b0cac4a44ba38d2e1a7a5d0c07d017d2e7e0fb81f0973b01f40cf492d95fe24b45424925942624945224aeb95d60f0a5cdc47f105227bc5a7882d107626da5ccc72501f21c9a5cbc45d042a11fa4f6c7f313da1fd25cac72506ce1c9a566c2af15992e4e2f885ef00ce01a44a34b91959a25125c7c7cb0fb92e363ee87ea9717076c5654b6380622d8a575c0ff15d52e2640f8b87905a20ea4d2c99b128d26de5aa899113d62c8c4db89fd13492e1634f86b493c311d413783c913ae2784559496f847a25ba557caaf09ca2aaa51ac48103a628d25c1c1fb156925d60e98974970307640e68aca96f70d045bd4a19867e28625bfc05700b2250a5bec94516e225ba5bdc2d106752de6015806900c12d9e0fa8b6696ef01b4035848c96eb0b7c1974b73865e13c419a4b7185ba0b6c4a24b6f812a250a5b6c23f12dd29060148a4096bf015c5af4b6b882a105c4a24b69884e10a44a44b67840a2ada54ec17f153929060718a4096cb0d1c19e833296c700a402c809115b92d861a5847896bf038c01d805e96bb03a419a4b5b815602b44a34b5980862be25abc1f503e127b60b9840708f9265608c811b128529be20c841b128929a623e83f9148926a6168833f066d2c5616e828f065d2c5e033804100c52c763da87c693771e343d149b98ec61dda53ac7630ef9256e4ad8a74936b1b1c36d4b1b8d8e1b824b4c69b0d612a2634d86b6934326843464b1f8ca219a2590c6510cc529ce5398b210f6d29ce5398b1f0f4929ce5398a890f1d29ce53989690ef129ce5398b1b136a26e43964a7394e61d9258dcb1b13762c743794b1b96322c6c36e4b1994ee2c643644a7794ee2c5c3594a7794ee2c5434e4a77934229dc34749a19362268433c49b1936226a433249b1936229a43294a7f8126027c53f8476933311a413249a7934e2662533c9a70bc6299c53785f69363269c4d889950bc9257e4af89ec94e329c44f64b2592be2c925aaca7116492d4e418884096a320cc41f4b4f906220fa5a6c81910492d2e40c882296931fbc4c94b478fa2) (q (ReplayFast.packedGroup 6 0x2b5257bc79315ed24566008914965f30bc59749b5936a256a63fc34b150131f65ca882c936b27f44da4b27964e0cba63dc6e3137d31e633d8b8898ef1e4457b4c75817202ec4a1498d931a20da639c0c1095a030a638ca1f0d4127f650f8968952f2a5c4fe4c6f8ed21dea636c79115ee1ee2635c78702521e2253cca7915ed29162298a44937b1b7c4de4c61943e1a8435a49b7948603225c3cb87136d26360db81b9128d29b617c82b5159130c61258c3097eb07dc5fa49bb869a2a0c27b833292c705ac4b1499993722662485c90b138e099c5034923890604dc4914abf869e2afa54dc9171292093454d4a1b86d2286a5f5c39717d529e63b987690ef629e2589c40f157d29161b28a4495cb01cc57249b1849e2512631c6c118c61b0a49ec40b07e9246648c891b05e12e0e241813717052eee1048bba96472c8c4fe4bed97da24f44d84bdb97da24f45ed4915922a2c4a4dbc915136d26664cc89ba967f266459f4a039332280a594c999127a2fb45948a6c94ef24f45f68a76963324f45f68b18934f24f44d34a1f97da287a596cbed16592cae5f68b2b0d2a1aa24f5c91513d527f648a89fc95ef26643d34c6997da1a4a5c4cbed0d212f3e4cc87a8960b120c58284bf15692f3603e81f703312c9648a8b2517992cf650e86aa975b114c021847c92df09244b74b1b963626f2625c075189529ee1b28a7a98cf01f46254915922a11fc43f84651101245643f8c29110126663ce83ab0f3d2a1e35d8a8696cf07d4241820716ce142455c4c6381be03744a34bed8d0e31943444a5588f21ab435c8a549283120c0fa81371569319618980b708f127fe241821b026e27fa472c7d911c92aee600882c926724cc55d8c6509052aee49983a718ca2aea5b7c09716dd24fe4da895a926b24d449f8af4927301f449c4937926e250457a493981c62f62574c47f06d22bd44a08a1a961f17c42f782ab0552123a5cdcb9b127b16d459385b6926724cc49e8af498cb3194240497f87f225fc5874c6598ca2bd44a08ae912722fb423e839514f52fb657a847f085a10bc5f68c6312020e0c4cc844507561414491821b09ee0b745fe83ed06660fdc1fd83451229266657a8941143611d248ac34f091d248e0fa817d13fe12fc5824bed874a2fb2574cc6515ea24fc3c489410faa244423f890d16d2206c219875f1272282441388810d2e02dc50e81f70d0e2cb43e2848102fa2ba45ce84770c96248c4d9890112122f4434986a30ee6210c599891513322e6a48ac9150d221a7c35d8a87166a2cdc59d8c6704361b5c3f289e918321b8c43686ad137e1ad45f486cb0efe1b7c3ca89bd175a1eac59e8bcf16821ecc4f68395169e1e7c5aa87a713d61efc5c44c67928202dc23a8a1b088a319a491c91112822ba44918c69074a0e0457b4c69928a31a42228911121a2da40fb842d086610bc282898f08ee26346304c69943611d2633c3ab13fd26662da8b270b6d2e760e98b9c931b0d3c21e8abe95d311f41ca83c7063a2ba2491c923123e0f1a4c7c07d18712ba650d83c715d22ef448f898f131a266413a4c6586d211fa631c3070612251249cc47f12720da457a4afb80f6030249cc47f08f224344888b6908661204188848302fa24e423b81d303ee2e7249cc939127a2bec5e5847495f72bec1868c0495f730645178af694f711f41fc8a1298c33184169848302fa24fc49e8383047e29ec1c6843907f20fdc23e848f13be0bec03f833d15f52f2e1c18bca98c328e411f8a7a98bf026c04e89c898bb025c04a89c898b7120c0c48c0698b326f436586de91cb239440e49bd965226f24adcb2912b526fe59489be966b2ca459a4977965225da62bc27f07fa0fd262ac2db13f128be1c18a2e98a712040bc8c5183a62b3a627c11103be2832626c483074e2af25d1c6cf150e2a445d14c4b840602fa624c183090126a618289a897f720d441b843517f5311e3c3878912f22ed25f5c45317d52e2e2408b8b096a285a622c2f705ea30b453e8ac098870cf41a1848e927731044c44bff88fa2ffc49d4bc9979211fa620c0d901a61232594c6ed01ce1baa5e8cbd1165230fc3334b29965219fa61fc6710ce612e432f4bfb906a2fec41b4c3d840e114c5704c3b854a0a9c4a44ae5816206345724c398086038c05f8c37897602f261ac16502d6059c2464c3386920b7c1974c31870625ba5c5c189171528465088482985f0a04142894492ab0f0c28183c491b7237c47188db12a92b1e23b82f9056a2b1a616c25108e9268e4e3894906d20f324d6c3a708160fa2597c34b065d2cce5998b2f0d821b0c35c86ad09821aaa5f3c3f9073a0fd24c9c99317cd2d2e4c98b4a937b26f44d6497d92fa19fa5e8cb290d012f9e5f38bd0972b2f9c4104a0194021f5c3f449ab93562e544d18770985726ac3b64be993561daa500ca0117d129ae3f68a6a9853119c10a8478984f11ec23f8423084210fc1b6811c95df2bbc23f4b5988fa080c5ac4bcb85a62f2a4c2c47f041e26125fdc1b917f52ba6574847c931b01144c64915922a2c7e5cc8b1e97ab2f5423c4c2588ba2aea611c18b031a250a610c483149e2ad260fc07d08ed30760c4847e92631fac53549a1830a061c4a149ed93da2d2a4d8c9b11342287c498865e982f305c547847c91bb102c1f748db91b623740614c1b8fb2) (ReplayFast.packedGroup 6 0x193432584b70ce52ffe23e840517fd2b360c48acc935726ac23d49a19342120a61ac90718693146628848097f310545fc4a478222291a5bdc27d16f523c6478847493eb27d42414abf887a2afa53dca7b08f92bfe57f847895a711342414bdf97be11f25b1c11316c5301e6038482934b26943e94c25984a120a48ac81b12292a960cf8aa515a526262408a0b096a2b2a58eca6b0fb21f6c54787b3163928565d789c49927120c2408c93156e11fc6248a1492af255c5544bbf977e2522519cc930905268e23e804315f22b8447588f911b529fe46a8a7e94a3080c07a8a5098cf11fc56d84b315ad32460be8974925f11dc4978c91047e27a261bc07d040630dc6334acd9766083c56c49a58faa305c4d24a5788ea093c1428a56976f024c23b4aa5954a2eda532c47706820b445324b4d8f9a2d1c4f68b4f16aa27ac5918991107620b4600893115d732043ef4be787b20f742474bf986ba2fe25d9cbb308e92b0623d81db01fa2b025d9c21b074e297a5ecc40b13a9322e5b0847a959f2b3c4fc4a3f824a3102567c2df159d31460ef8c5094a301f45284b9f973e120a5d1c69f14aa1aec5d14b2593222c924b6c47705a225b2627c245086e0baa546c48303ee05ec55a49cb85be282a58cc6ad16312b5656a847697ef00ec5fb4bbd88162ef2626c48308ba31325e3c47701c62f1a594c69708f21ab450e8b28981b02d423c8c65181930ce6328b72945f28bc6194be184862f825b0cb6113960e5454649cb851211d25cfc20f13b12d865b0847494ff23fc46d4b7b869a2dea5b0cb61090629fc18b8315193129fe53f834d16e5258e0e8821701ca258a5fbc07d17ed29fe144847496c32d8423a4c5f80ea28ea5dac13317692d865b081df18be31aa5b0cb6114fe31aa49ec395127929fe0fb8c6502fa086c55a8315062e32625b0c47518d60a240ef821b18be2d8453f8a0c96c3086c0fb817d05122d8455a8397173e272c6278a3f12ea322c5ec81df19222dcc63f8b6506860d4c23c8bb311fe083451c847f0816242c5f38aeb070628b44e88b4d159a11444d189531466236c03f8989033605d409288f51585317e10d8c5f141923ce51088f3158126260fb817d00fe26240cc80d31775322e16884751916086c6354c8b88ea322c0be81df194a104c20c841b15962cbc0c98984991711d4645821b18d5322e64581df194a0e5c2278c6b05122d840fb817d141a027404d899f14522e5c23c4ca583ee05f40ef828916c22ad41ca8a0d18be297a645cc8b043631aa645c17d03be0a245b08c8b18d6317c50649e188162782651ca031681310e21d8c4293c32efc4f04bb1948604ac6204c6b872a297a4d5cc77135631ac4bc8c63127d2f7e1ca845b07a629ea4c2c98508f12bae4a6826b15d62f7a523ca4707f20fca5f8c0e717e12b2617e8ac897772eec5d84a1b938e286c4a44ca188f230645794c9f81f6251a64ec4830616115c64948db9486236c4a34bd985a22f6264dc0cf019a28ea46ec28911b93266144840b145a2f9a5ecc47517b2120c144840b17ce0e0c1c089e913f12fc661b8bf093070e0c4c14c97891a310407080c292cb084c07689649467090c5198ac898a3024c6284a5f88160a245504c4f85b2313a51cca3915952f665ec84749603210c4c84afd95fa2c0427d8478992b02ec588491d98ca0ce246dc03f11b52f660be828908162f641a5839507f224725eccbd90436044464a81df08f2282c62f81f7160924765b98a2f07e9246e47c8a4297b30e545ec48f781ce0d0402f4bd988160a245504b6198ca02d45b08b7298131a7c60489bc91e30d2c4c04c3593a22fe264acc9508e923fe06a88fe959b0adc5664bdf83be2f7c61a8a0a992b32544f14c358136250a47fc07b147532560be8c9508f20c4410d811103be282c16c8c7f08e9325610d811103be05f464a8c5f141532560fb817d016a086c5cf8bbb041a11d40ef8111159606540e68a0b05b2026c64a8289081623fc0ba8be7186a0e041c18b7f13d223c453f8a3f158628ec5ec80d511ed28ce1818a33123624744c38a5e992b282c56582d903a207340ca8c4114760c2c19f8c9099272ae42848ab699230cc4273833693831b2c4df4b3d8546019253eca7d09012a4649f8a9116792ef613783c897ff2ffc1af8bbc92c707fc4b149eb93d627025fec2bf17f92b6605a8ad8991f1f645354c8d98561dfa494c92913ed2e465b88b9095cb025457249ab8ed21d7c4d54c8b840e114c55a4c89985a2b72605cc0b137930ee2f88c3b0bdd27d65c184d313e9321e4d38b20990b1e5463449cd939227324fac13713e92cfe0fd804301852b9e5eb8c7694bf297c57349ab94ea2bdc3b989b8980f05ec0fb8c06967b1a5c53b893f167a2c6259acb35135525de4bb89aa966f2cd459b49af92ee2cda4f5c9eb135d2f3e5e78b3e99072f3c3df4c69979e1ef24bec97d18d12f465e88c68937f1b944df4b898cfa2e22522ca4508f929b65368476989f313c24049e788f20c3c136834913cd2bce23c826f15e5256e0fb8ab496332c644ad498d931a20d255fc461157d2c6e3658b1a99031f143e44af1938e2da45788948934307dc4d08ab4974307dc5d04b87969e2e1a544c3571625287e50f8a889217243c4854af186d20d8c5784bd588f2118c137835505822f5256acad30942)))) (q (q (ReplayFast.packedGroup 6 0x29ae4138a6b18022e1c6098a2908e9267e3e2886d143a27cc4138b87180229ac3ec87c90f7229e449f89fd0d5a30644cf847494ab29545d189a90d2d2f5e5eb8c68981328746044cd7953e31c466b4941924625040b4847918ca0d2419c804311ed28ae66a817d012e11dc46988cf14562f8423e8a87043625040b4804311ee3032543c7e510862f843d986d7012e192c4d98477013a32f458f8a9f0cbe2c846388a8718f62cac5998b3519ae30ac5018a2b10da20a423f847b0ee632343e289ef10362d1c3c3878912f20e4c3af89570ece2d043bd89ed18d2300a5a3c9ef103632143e58b4713da2d3c592883b105a30044988aeb15ce1ee2601cb4f0f96300c5924cd7953e1b5c66b89a918161ab435a8c35943a31625f0ccd517c2086c635847497c32a3c36b80970c96027432f8b2108ee2f8423c89a90d2e2a7c4d98cbd18e230d458f8a8718f628ac3b98c8d16562ccc59a8c2b0d5627f443687c516861b5c04b864b013a197c590847717c211e44d48697153e26cc65e8c71186a2c7c5438c7b05be233c4698cd514561dcc6468b2b16662cd461586ab13fa30fc1f38a2e987f1f14547877302fa11dc23c8395069221b440d86d708ea0a2420588430ebe1d9c61f877b168226ac64187cb0fba2d2c48a8a6b0fb21f243dc87b11706010c5e088f712392d0e3f28b4299af1a5c61a4b438ee6210c3af8767187e1dec5a189ab19052f8666a8a2b02fa27cc23f4a2b85be28ac5f0847f19aa083c5d9817d19ae319418b831516ae11f464c847499af0b7c4fc8474945711e41888c7f08e92f8623a83a714bd335616f8cd513b611d2563c477086e2b1c5d78be1129132d623f81db19693356241809708ee234c467894b19aa27a41d98a2b08fa120c18a83170906326423a4cd585be27e423a4a2b865a010c47b83ff02d228aa470cc4902f22382669c91711b728a450d49bb851226ea576c04315d9232646588c91186039c19f88da99a312040ef898896fb1d9c5be496d88ee0cfc4b64ccf85f211da53ac76914e9311e623847a987f30fc5e74bf7973632f43264afb81aa2bea569cad317ed32ee32f8cba999b31a461fc7730ef526b614489ac97130d341688a9a98f311dc21b8ac497372e6c63c8b89187e2c8261aca1f18b226f447dca1d11752ec623e8b59040603d45f8807516fd2f260c580fd1791319e23f81db18cd28fe51f812f148528fe51f8bb098eb0b744dd49b9841e02d44dc4adf99862b7a45dc6ab13f92a1623c834915092c665f68311065d2ce635a89c0934f269c63c8b89187e321a65dcb8d0cce2e2465e864d190d2cb65968cba98d31e5c6344c838f2e320a5e7c797179d30ae6158b38918330ac3c04be997d22ce25becbe90f0126fe36689be937b1b344de497d92fa1a92595c97d16552f465e886a2963f2f44352496997a22caa5edcbdb12d12e6e5cd8b1e97332e6c5cc49a7934e2c7a65cccb9090527464e884829337266c23e4c2f985e2df2657ccaf09052c1e5838482926b114c49a49e59206279252dca5b090522f645e88c092ef301452f4bf987020e945fc4cbb966632ec4bb4b3188f21ab450e8b30971b269c5cc496788f21ab450e8966996b11fc0bc8cb495a7081c0fb8ad2976f2d845db4a9185b62a0a53bca7715212d0e40d8b4313da2e3448a4bed851211d25f3c2d105be28d423b48ff816a23fa4c3c343067a261c5f3847d02d204dc02189f092eb25d45f64bf5830e2fd2548ca91163122fe45f88bb18ea2fda552caa511f606624f2c90913ca30d2665c3b109052e7e24181f702f602d45cf49b983f6296c5d9818903e12bde57b87731371332602188ea998f329423f4a538086294a662c11108f5330e19480db08f1330659c875f17d12c4e1a68461087a2c4a65fc127147d32f632f8a9f196132ee5d18c7a99730e541d5847d03f6296a4ecc21b07dd296e52d84d513b12dee4f48b7a996f30b4510495792ae2692486c90d0fa532d623f80fb0356319a583c1f702f62c1a59ccb390ee61dfa659c2bf19412c865cd8b2092d730a44b54cb18cce31e2657c413189929260228a48977f0b4416f8c5308ed284e23e83951425259e35c86ce930311d41aa8980926b081c5d68af8926f11fc1b48937126a259a493c02f015a02a2612cc25090525ae4b580d115e52b16562847692a711d4137834b12a5278623a834b04de278250bc4810222285a4ebc26f0816275a4a9c9530816249c5df4cad819a2cfa496c479069609bc4964b2f80d201724e6c9cd090525164a28a2d165d313e15a8c4e9957120c18a8c4c99530ffc1f6850507d52abe5578474921b2f9c3ea4ac5848a2b12488c911121a244c2318a1a994f0e5c1cc895a972f29f44c448e1989a11fa513cc490826289a460c075118231d40fb88e091cf0d244734b57826e2d5a514c24d05fa2712551c4811546282a4cfcab507562f624c2c0b514752f66137846317b1254e23a826f08160d2c1448ab295532aa44a989a4965f30145fc49d193a23132571c1911391266e07b899b15c5329624081111715309622e8c2509f22af25a6cc770f722d325ddcc650616299a5b6c2d716d923d66148463142211e25f6cb6108ed299e0718a6697b72f6c5f6847692b7256c2414c299852119423f4c3b9222243c61d847496fb25141278b7c92fb25f43388bd11366) (q (ReplayFast.packedGroup 6 0x2dfc5028064961b290c5868946940b05544c44b1182ae0544588805f00ca281415189f6984b11ec5b18111184a314264ac483007604f402b8c950186032c52d4c25989205f454e8483016611741d38c2515a530f661e88f912692bb647c8aec97c70e9c24148e395c223544718be2921311e44848cb2938b11d423c826f14ae32824bac17d022225d2495c92b138a2e5c6674b6996d22ebc4a482bb15bd2c1e614846308be2c1c23f4967807e2a925c6c479143a1ab434b8b8d17a2259c59c4bf798e22fda56ac47703a601e456a88ed13bd25ae4b58ad69847308c5514cd189022d8c6118cd098e3269c32f8a9f18e12ce64d38b3893831a5c5c68bd119762e8c32f84770c962a7c64389c098c32e6c5c28c610d2e234c5904b2f80562cba469c9970cbd294623b8a5111a522fe0fb88be971712045d98b8a966711f40b48aec9353010c0728201018531560be895a960b07dc58249bb93760b7416d8c5512ee11d24ddc9bb08e9315662a89a917aa11d24d4c48108fe11ec62a847913522ccc23b4c55890211d41448c55060e0c245168b1f18ea11d423d817d17ce26ea58fcc55060e0c2c23a828908fa248c58f4c5588f6315423a834d0512286423b83f908160e5452389d916ea2ee263ac21b18ea25fa62ac475051211ec23e8a71124631d462a897694e305f41a68bb317ce2a0257bc15d155d31be6378af6991f2d2c6474af78ebe2bda557c21b18ba2ee248cc475049a2464557499397b211fa60dcccd17562e3c63689310f92306c4c94c8f969e323c5384993932631f45ca8c9e94e32aec64fca55193d2e9e63e8b01174e29c441c8a9713d5327e5808a3f13d5319e3af8a7491b70b441a688da92e711fc4b98c670106327a579c26b12892e761ca890a98e3321c6384aa583a601f45528b9c95932b2423b4bc588162f12551caa30901254e205847912a626045794aa383b62a8a564c24315912bce23c8af3146e275a595cabb160125f64be8b2a98e331c461a88bb13792afe2048abe9303260423a4a7594ea25c25fbc7731755298e53184e1122d270663889c097a72e645e98bf6960320ec58048c18ed2230252ac84314a92d564218b5494e3210c5384a0394062d125e7cbcf16812bde57b8c8298ef31dc3dd4bbf85ba2efa639cc7308f92c16582848291eb117447a4927810e078c4934a6588fa11dc532834105a2313c5ff4c73807a02cc6394981849e260255cc48315722af25dfc2db177e2f9423f4bbf83b62efa55cc50715712cce10d8ca49833306460a4c8199022cca639cc7315c2246c57c4ba599862e92627c2f9189d2c1610d817d160931fe1888c7e99af120c40d84811086086c66b87e511c9314e629848091bf237c4a34cab883e32aa629c1db18a523ee63280b515e527064e088fb137d2ffe4e38bfe97ef2e645fb4bd397a62e6a5ecc3a517b128de15f8c04978b2f145504c9d8292052c246499b9336251a66bc81b19ad265e4cb848111c205f464e4997932e11dc23d84750902024c0e981df146e2a64240899708ee11ec23a8c9114be0ea41d28b7113752a662418a991359265e23a833f17dd335e66b8997132228fc4af89ea97a72f4c65849f188fa01040a789f092bf257c5a98c0113de209a500c7d914012e565ca8b50980330045a84cd7980220ba599c7cd0fbd2d163e58b4492d325a45994b2b96562cca5aac86b16a92c8e4358b2294ab21b45aa4a3f90da2c8a558c04515612ec62538bb09427284c23e4cd199a21202470c17d11c12bb6576847c997f32fc51f4cb9874e32e2491c92309052f265e4847e936f02d40fb89b696ef06c45bb4b1f98ea25da478c475051223c2598cb2b166130565b88a82919f23344658c46918b230c4628c4694270fe4509497195ee1ee264ec30b09052736241818904362732648c11104363242668c11119a1287e63b8c82999b1d9c6664c7198e2287a59cc69f167133364608ccc97cb120c5f28c9c977312040be8bb8952f2a5c421897091a711dc4a18b6f178d2a2e17e8a8a936b11e43568a1d1369248e10d89229983330416f89bb08e9330604b847705be330446988cf1296305416f88cf012e234c04e8cd50dae11dc32589b3197a2c7c52a8c7b0cbe2c8466b8cc114561ecc5958b33166a30ac501804303ea206c05a8afb1282311c23a828913b6102c50788f7167e1d7c1ff816902de05c4069876707de1f944f188c1075632e44368773190a210c4dc820d0ef6209c52e8b4c982b11e41a48b19182a0a2423a4c158692010c6198c1511ce27fc47b83811951250623b81f5016a23245f78474945733545158941043631ac23a4a2b9456252c16f89e513d227e423a494199aa330404b82df11a6233c23b817d08ea0a244a08c6a998328ac4a5847d072a330423e8cd5162611f416f894b145627944f489f908e92c4e589821b18d611d2589cb13069a11d2660c4790582118c23a8bd9194127961c0835b13c92c4e16f894b012e027466a8a2b08fa0e543d8881b08ea0a24589890b10862a3c36b84770c9626cc65e8b1f14aa31ec32f8b2b16662cd46608a030f8a2d040be89dd185227cc41380b5143a07dc1ca877310da2a7c5908cd7191a2f5c3e587dd169629ac3ec87c90f7229e423a893f1452286c6698a0912da10ec5c38697180227f44cf89310d5a0ce43f289871779) (ReplayFast.packedGroup 6 0x2c8e59188c3147d31564618c54960b230c5824c8f9186323a60dc8c318352dee5bd848294ab230c52a4cd79186335a4e6c8c31399248e4618922973f230c5cf4a5b9186296a546c8c31519268646189a093eb230c4fa4c079186301a4ffc8c313fd316e4618c5a93c7278c2414a1191862842584c8c3161127861ce8482939f230c4e74c5598aa120a461c481118611e4188845f074e2782576caed15c1278623a828913c122f60fb817d117a11dc04a8aa49187230c652847714e22b3423f83a716660ffc0b48a93148a11f41da8bf9086e2fac4c189e8966707dc566847f14e22ccc2298beb1186329423b82d1062a2ecc1d38bed126611dc4a28a7b186210dc11f8a6d138d24ce566847f14e2104c22e8b3308a62fac23d88c3194a11dc5b0893305a20e9c4dd80b5008611d42058bef069a283c5f88a29167e01fc5d48b689667230c652847705a2230c23e84750816329423b8acd08fe2fb44dd804303f604dc5708b3317660e9c22e8a7111c6230c23a8bed069a2ec2471c8e301ce0ccc5188bf9145a25144b7843716da24bc51282970791238e23e804303f602d423b88eb017e238c03f834118f12ec64dd847d026e010c5d883329767230c652847717da0c5c5b9834d08e930ee2f885ef18760a9c5b448c393c611d2538c475069a29c446588c302fa2fb45d980b503ee00fc23d8be70666039c4648c1f136d29c623a89e314e22acc4cb81f7016a11d45f68bb308f60d346488975066611dc23e80e7068205a409b804313462ec446a4ab3959a11fc5f6847514e22acc5d9847b08ba2a0c57487c5069a0ccc32f85df197625f46628a8902fa206c36b88271702246456589890ebe074423b864b135e0cfc5b28a23153e28a41a186971382172c05a81f718e22fa447f8b7d188e25244878a6312562fec21d8bf7185a093c3b9890d143e2f3c5c78b4b169e2c3c23f82bb08ba25842188af5184e0dac0ba817713d2325c49d8ab117212c3e5878a77133231dc3e48b1d174e280463f8b28929311d44a48267081624a248ccacd08fe2fb423a8ab308ba2a0c574834d14fa2464577894904ce102c494c92907912a0e2228a8294e305f45d98be708f52a9623b80e315492ac61358ab0959b2b344f18474959b11ec23a8acd14e211f2544c45d087a2a22538c92114e22a4418b8c989567110c5414ac588ee0d0456249e188f211d449689e0978727a42414c5f8162317a56cc1fb026e30a456c8bc308f124861448474994b32942418475051224845598a4108fe32ac5dd8a33189a0d345ba80e3083a0cd458a8b73182a0c644a684789957290423f8ca5090611d4559847d04d632ac64c4a4182f211ec0ed8ca5090611d41448ab31482074c5488acf123e2eec64c847c95230c545484ca588f626ec10d8475069a0a244908ca503a607dc0be807d17ce2f3446b895b14822aba4adc95b15020c44220833308f229a45f84ca59376038c10d8a4103ee05f46528c65174229245578ab4994b086c23a8ca5069a0a24559832f08fe11d416d82dd15e5256e0be895b17ce31941974b15862209a460a4921924211d41a683e5162a2a44602492188ea0d341f283e10756290463283a7090626ec490894f061a11e45c1839508f924866028ab312420e9c6328475069a0f8c1f283e10756240c4a582dd049e30bc1998aab12f60a4459e8483043605a40fd8b5f18412cf61ca847c9707038c241821b08ea07ec5c18b3d192a063c5558c2116de2dfc6444ab3956611f45dc848316ba0c5c18a8c9908e92ace5ae8bb91776120a5aec47b08ea0d341448bb9090629045ae8b75074e102c52b8ab316e62a9c1488bbf08fa05a46298bbf08fa05a423a834d0512102c5598bb909062a9c1488a41155a30b456e8a57074e2e2c5ba8b5d08f632bc23f8ab9040e11545d68c39165e01dc03989c3187a31cc4a38c2302c62c5a55cc47b08fe076c55c8c2902d2120c55b8c93189229bc51381630432056410b8ab1039e2de458b88f300c625cc5bb894698a7314c470847f146a2b5450389d116ce058c0af89f115622de44cd4bbf977211d4144834d065e2a9c5b98a410816295c5c58b7516ba11ec24183a718a62efc23f8a3313a225364a68207131e01f45e3847d17e22a742298966971711d41448bb9090611e45c5845f0572254c57f4bb997720b7c57b834916322ee44dd88bf16de25440be8c5d15ee0d2410d895b160a27ec6328c2916ea2ff45424bb9843629045dc4b8b8622117c5424af784362bdc23d8b8b18ba05f46634b8b88f62bdc10d8b8b148211d4205834d05122ab46168add08f202d457b8c2904362724571807314e627725c5c17d198f30a44fd845d198d2b7604b805915b92bde57b847908ea102c23d8a57160a102c52083a7078629c44f4836b171611fa59ec0b501c6086c0b48b8303f62cf464a8a4e9887310c5c44a41822211ea59ec0590052038c0218b3d148124e649c8483192211ea49cc93908f20c44470847b0222314249cc93918ca238405880b3132a314423d4939932e24e423a8c2508fe2b9423d8b6312ca021c088809316b6309465a847a96b72d6c586802b005e249c07588d9008600ec23e894316c22f245608b0b041605d452648d980560a24205847b01c605e446c815b02b22c4466848d988f600bc01581df0222038c5108ac111b2))) (q (ReplayFast.packedGroup 6 0x2fcc5f188d500c6319447588de98cb0d346328b7296ff2dfc5938c6518952f8e2058be31796315c1c08a5916f5335652c8cd493c729644f14bf394b22fca5e1ca5917852f8e52c8be293c3278452cca59137611d4205828914be26041d283a9183126ee4dd8c6b08fa010c48280e3186e11e2635ca5918d611d2482c477120a11d423c834914b212041448a5f179625dc6198cb918522402482c90514b226ec34b864b13662f444b48a1108ee10dc1688a9f0ebe12043f28a1d016a11d42ef8c6b14be2f2c4bb8a0f134e11f43d983ab19720ac46568b3f1992294c5d181fb137230a41068ac515921ab45c68b370f8a11fc4138c110b9631845f48a3d16d624dc5b48c3b121e2f6c55487731636306a482ca59120a241c1d48bc508e930460218c11181e233c46289a8942329644dd8a1108ee22fc4918481117a29446358474942311d452c8a1118d611f2508ca1108ea29646354a1194220a2423a4a11942202d423c8349186528464dd81f7090228445f78a6709e2248c0218a9514b6302452c89bb03ee120450886d717321a5c5e889690ebe26bc533864b17362e8c63d8be914b630a462a8923008623ac54a87b310361f946668a0313da29d4640893113de1f143e48cd70fa61f5460b8aa907be330c5fd8c0116462c0455d8827173e11e415e8afd077e0f045504c098c962e6c61486d714b226ec34b8c09019a1aac5c28c590d8611d44fc831b14be2f2c1d28ca094eb26ec533864b1246010c0fb88eb152a1d7c36b8bef0682172c3d9869714ea282c5c98a430f661d7c4628c6d0ee62eaa521ca4318c61aac49f85df17b5282e4678c6d0ee62eaa508ca590756297c23a4bef97de11d2491c47501c611dc0738bee94b3120423d8a59124611fc107821b1421248e52c892314b226ec05a8697194a192c23b811114160b7c36b847d0f622edc32f88f5040e11d41a68a29173a177c6388c8715c63304468898508fa1ec436b89bb0d2e3294325847714162edc2ef8c710cbe321c47a820708ea2b2c5714985930a2a3c06b80d512262c2452d8af1037a055c5da8a2095c7282c52c80b515c62a3c47489c916092b8e5848ae314b52a3e4dd8a59130a2a3c3e286d70d2e329432589b317a211dc65e8ba318f62cb46158ca3173a282c16f834d145228242058c5b104e2a7c1ca8c291936274c4da89130ee62304637881b171d244e48982b516d12b2e52c847d14163304088821b02fa28440cb8acb141630a41ca8bb7194a11dc16f8a7d08ea2e7453188da91eb282c23e8bb714b226ec05a8ca508ee044410d81f71422258c582820d027a055c47a88d706be0d9466089a118be2fd465f81bb08ea32dc50a48f59376296450582df194a11f45db8b0502ae054c0b0813d04362844106896303ee23d41fc8395016a11dc0888aed142629a449283d1175e262c5328a7f158d262e66089a118be32fc23a834d142a236c4c58cb69417282c23f821b142e11ea505c17d08f611d4088821b14162b444e58b0708fa29f40ef834d04362f9c0e988f5194e11dc51489171216286a583c0b514b1272e4918a5988f229644e5821b18ca2c1a4e5c47b08f22964231847f0222086c0c481db13960d24490832e94b32964652847694b311e452c847f058230744c9821b05a211d41378bd5151623ec57e817d03ee329c62a8911174a28ec03a89c91296328420589d4971f2e3c6338b4e94b311d423d8a59043611e452b8a39061e264c665890104de04440ed8189139630741a48bbd08160f541e8895516922b0c10d847b0222076c0c48988958711dc5d7815707f22b0c62282b9145a292c5304a3983b60624088821b1471295e23d811103b6086c0c489cb13f1296652c821b18ca315252cc47b0222086c0ed8189139627e260ec47908fa307423e84751202086c23c826f026e102c52c824d14ae05a40fd804315c227d423a840b08f20b045ec89c493eb11fc4fa8c65125a289460283c8932711e410d899308f62d8449c8476932711f423a826f081629641768c1d11f627144fa8992983b086c2318c1d15b12bb6652847715da322c54d821b12b211fc0c48475081623c44ac847f03122a6c10d80b5139a273c08d81571416234447948f188f223c423d8c2d022203ec479899d02ae23f44b58c6515192566652847715da2564463847508f2118c4f38901142a2f644d84a1585a20d345ce8a14918f231c088847a918f1d7c46389bb016a1b5c34b8ca50c9626cc5e88477197a2e8c63d865f0f8a2a6c57688cd134a233c4ac88cb0436258c0be89ff131a07dc5068c551422301c56587b1027a209c0e68b31041a26ec0fb8abf08ee0b445ef8197130a31044ae8475173a310c5634b31903633044d08075193630246668b8f0ee62cc254dc47b14fa076c54d834d08e92a6e652847715da2d8423f82d112b22a6c23a4b318dae2cc44d78b3b1946323c3e48c6d17562f4c6044b4f8f92323a60dcca3183533260fd8cc8934327244d04a5188fa29442404cad816a0e5465c8cad08f927be40d847f105227bc5a74a038f661f145014c0988f21ab46044aed88fa010c0fd813702d22bb254dcb9d1535273623f89cd08fe083c0428b029353290c4d48c9694ff039c53f4b4f969e2cac591cb2314aa2d52480c90112112fce5f9848292d725ac56d4b23964627aa665c13f1995) (q (ReplayFast.packedGroup 2 0xa2423a49e388ea278c144847d090232940b4847717ba1204652847705a2283c1448bf308fa05a41a68203008603dc07a8b7f11a92f765ee8b5918ca05740af81610902329423b82d1141e0a245f9816912c6080c02180c31896270c66a8a0d08f607740ec8be311aa018c4778c9c91ab120465284770512) (ReplayFast.packedGroup 1 0x4f183f908ea12045ee8ca513c6278446e4bdd93c60fe45ee847705a211d41a68bcb127a0e045e1832e97bb)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008806000080080000000000000000020004010000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008806000080080000000000000000020004010000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008806000080080000000000000000020004010000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 76, 86, 101, 175, 187, 205, 206, 215, 219, 234, 250] 0x400040008806000080080000000000000000020004010000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
