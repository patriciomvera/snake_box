import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xde1ac33863)) (.fork (leaf 0x2022043f861) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11361f26a)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe05b9370)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x146685508)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11f80e)) (leaf 0x117197)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13065927a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xfb5ef3dc)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1606b9296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xb4d62234)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x1398c2)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12a824)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x152e9e28e)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd45a1246)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13b66f4dc)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x108e0a264)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x16f6d729e)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 28 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 42 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 50 3 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec578ab)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xb214424809) (leaf 0x118e2a26c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe5dc4250)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14c69128a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x121892)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x136e6627e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x101dfc260)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x165ec4298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbdd742e6)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128649276)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf3de0258)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x15a6ad292)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xdbdb024a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14167b4f4)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10de14426)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x17a6ed2a4)) (leaf 0x1722d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 44 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 41 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de33c5788f)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x115623444)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe35bf24e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14968b288)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x120810)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x133e604be)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xfedf625e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1626bd578)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xb8d6a236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12b8a6)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x156ea6290)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd7da8248)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13e675282)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10ae0e41a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x151872)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 14 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 43 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 37 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb0d5a2b2)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x138840)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe7dc838e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14f69728c)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd0d9a244)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x140850)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x131832)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1696cb594)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11e80c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12c651278)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf7de825a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15deb4294)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12681c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x144681286)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x110e1a268)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x1816fb2a8)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 49 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 42 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023fc4087f)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x114621440)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12789e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x148689288)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc758723e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x132e5e27c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfcdf225c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1616bb574)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb6d66234)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xeddd4254)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x148860)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1418d2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x109e0c416)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1508f0)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 43 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3946a8c5)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11ae2e26e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe6dc638a)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14d693524)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xced96242)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x137e6827e)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x102dfe3fa)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1686c9590)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xbfd782ee)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a64d276)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf5de4258)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x14a8e4)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xdcdb224a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14267d4f8)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1348b8)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x17def42a6)) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 38 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14227c4e89b)) (.fork (leaf 0x15226444809) (leaf 0x2bd))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11762726c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe45c124e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14585a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xcad8e240)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x134e624c2)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xffdf83ee)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x164ec2298)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbbd702de)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x126645274)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1498e2)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd9dac248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x142854)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10ce12422)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1776e72a2)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 37 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 3 3 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb2d5e2ba)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11ee36270)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xe9dcc252)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x150e9a28c)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd259d338)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a66d4d8)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x106605262)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x16c6d129c)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc357f2fc)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13d84a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12e82c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x15eeb6294)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdf5b736c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x145683504)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x111e1c268)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1857032aa)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 0 6 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e440879)) (.fork (leaf 0x2022043e879) (leaf 0x15787e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x113e2043e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe0dba372)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1448d8)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xc658523e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13165b27a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xfbdf03de)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x160eba572)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb5d64234)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x121e3c272)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xecdd2254)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x153ea028e)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13be704de)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10960b414)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1706d929e)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 13 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 50 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 5 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba354668c5)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xd216424809) (leaf 0x1378be)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe65c5388)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x14ce92522)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcdd94242)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13766727e)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1025fd3f8)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14d8ea)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11d88a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12964b276)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf4de2258)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x15b6af292)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xdc5b124a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x141e7c4f6)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e615428)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x153876)) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 15 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 38 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 26 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3545a895)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1368bc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe3dc024e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x149e8c288)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc9d8c240)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1346614c0)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xff5f725e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x14c8e8)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xb9d6c236)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x125643484)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x157ea8290)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd8daa248)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13f677282)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10c611266)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x176ee62a2)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 37 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 22 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 40 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb1d5c2b6)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11de34270)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1298a2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14fe9828c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd1d9c244)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x139e6c280)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x105e04262)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14e8ec)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xc2d7e23c)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12d653278)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf8dea25a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15e6b5294)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xdedb624c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x144e82502)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11161b268)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x15587a)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 31 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3345688d)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x114e22442)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xe2dbe24e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe619431843) (leaf 0x148e8a288)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc7d8830e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13365f4bc)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12f8ae)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x161ebc576)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb7d68236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a844)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xeedd63aa)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x155ea4290)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x124818)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13de74282)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10a60d418)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1736df2a0)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 47 3 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11be3026e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe75c738c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1468dc)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x122814)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x13866927e)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1035ff3fc)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x168eca592)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc0d7a2f2)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13c8c8)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12d8aa)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15d6b3294)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xdd5b324a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x142e7e4fa)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x110619268)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x154878)) (leaf 0xee19c2b847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 30 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 38 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 23 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 49 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da394568a5)) (.fork (leaf 0x1922a444809) (leaf 0x63e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x117e2826c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x128820)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14be9028a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xcbd9031e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13f8ce)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x130830)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1656c3298)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xbcd722e2)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13b846)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x159eac292)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12589a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x140e7a284)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10d613424)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x152874)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11a804)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11fe38270)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xeadce252)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1478de)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x123816)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13ae6e4da)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x107607262)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14f86e)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc4581300)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f65727a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xfadee25c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14b866)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdfdb836e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x145e84506)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13583a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x15687c)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 31 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 6 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c440871)) (.fork (leaf 0x2022043f841) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xce12423843) (leaf 0x113e2026a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe0dba24c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144858)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x11f88e)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x130e5a27a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfbdf025c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x160eba296)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb5563234)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12163b272)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12a8a4)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15369f28e)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13be70280)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10960b264)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x16fed829e)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5a8b3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xd214424809) (leaf 0x13783e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe65c5250)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x14ce9228a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xcd593242)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x136e664ca)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1025fd260)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x165ec4586)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11d80a)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x128e4a276)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf45e1258)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x15aeae292)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xdbdb035e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x141e7c284)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e615266)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x17aeee2a4)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3544e895)) (.fork (leaf 0x13224444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13683c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe35bf37c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14968b514)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x120890)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13466127c)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfedf63ea)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14c868)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xb956b236)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x125643274)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf05d9256)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1576a7290)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd85a9248)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13ee76282)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1338b6)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1518f2)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 43 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 37 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 40 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb155b2b4)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1388c0)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x129822)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14f69752c)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd159b244)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1408d0)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x105603262)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14e86c)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11e88c)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12ce52278)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf85e925a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x15deb4566)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12689c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x144e82286)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x110e1a432)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x181efc2a8)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 45 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x114e2226a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xe25bd24e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x148689510)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc758730c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13365f27c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12f82e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x11b806)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12363f272)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xee5d53a8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1488e0)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13d673282)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10a60d264)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x172ede2a0)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 14 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 43 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c678cb)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b62f26e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe75c7250)) (leaf 0x1161a7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x14685c)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xcf597242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x137e684ce)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1035ff260)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x168eca29a)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xc05792f0)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13c848)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12d82a)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x15ceb2294)) (leaf 0x3ec3f87c0f71cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xdcdb2362)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x142e7e284)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x10fe18268)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x17e6f52a6)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 30 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 38 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 49 3 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x19226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11762744c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe45c1380)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14b68f28a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcb58f240)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13f84e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1005f93f0)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x164ec2582)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbc5712e0)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x126e46274)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xf25dd256)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1596ab292)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12581a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1428d4)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d613266)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1776e75cc)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 14 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 44 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 48 3 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb355f2bc)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xda14426845) (leaf 0x11f637270)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xea5cd252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14785e)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd2d9e33a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13ae6e280)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x106e06262)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x16ced229c)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xc3d802fe)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13d8ca)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12e8ac)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdfdb824c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x10218428821) (leaf 0x145e84286)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x111e1c436)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x185703604)) (leaf 0x1b235c2c857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 31 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 16 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [43, 44, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023f44087d)) (.fork (leaf 0x2022043c871) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11462126a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12781e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x147e88288)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xc6d8623e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13e8cc)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xfc5f13e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1616bb296)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb6565234)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12263d272)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xed5d3254)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1546a128e)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xd5da4246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x141852)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x109e0c264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150870)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 43 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 1 6 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da394668c5)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a62d26e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe6dc6250)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x14d69328a)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xce595242)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1376674cc)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x102dfe260)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbf57723a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x129e4c276)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf55e3258)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14a864)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xdc5b1360)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14267d284)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x134838)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1538f6)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 38 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4f897)) (.fork (leaf 0x19224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x116e2626c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe3dc037e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x149e8c516)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xca58d240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x134e6227c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xff5f73ec)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1646c1580)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xba56d236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x125e44274)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xf15db256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x149862)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd95ab248)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13f6774ec)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10ce12266)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x176ee65ca)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 37 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 51 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 40 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb255d2b8)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11e635270)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe95cb252)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x15069928c)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd1d9c336)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13a66d280)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x105e04406)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x16bed029c)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xc357f23c)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe214427849) (leaf 0x12de54278)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf95eb25a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15e6b5568)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdf5b724c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x145683286)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11161b434)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x184f022aa)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 31 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11562326a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe2dbe37a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x148e8a512)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc8589310)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x133e6027c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xfe5f525e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb8569236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a8c4)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12b826)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1566a5290)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x124898)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13de744e6)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10ae0e264)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x173ee02a0)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 43 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63cc6d8d3)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xd613425843) (leaf 0x11c63126e)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe7dc8250)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14ee9628c)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x122894)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1386694d0)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x103e003fe)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1696cb29a)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc157b2f4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12be50278)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xf75e725a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15d6b3564)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdd5b3364)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1438d6)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110619430)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1548f8)) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 30 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 45 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 38 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 49 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc568ab)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xd212422809) (leaf 0x11862926c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1288a0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14be9051e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x121812)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13666527e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1308b0)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1656c3584)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbd5732e4)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13b8c6)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12c8a8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x159eac556)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14167b284)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10de14266)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1528f4)) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 38 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 3 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 48 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 41 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb4561234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x139842)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xeb5cf252)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15269d28e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x123896)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13b66f280)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1328b4)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14f8ee)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc4d82302)) (leaf 0x114197)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12fe5827a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xfb5ef25c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14b8e6)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xe05b924c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x146685286)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1358ba)) (leaf 0x19e31c61847)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x1568fc)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 46 3 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1a3c4c78d0ae61e64188839506e91e1611784488f070f8404181708f03037406f844c8eff0f8c04381708edf1f842d647658eca1d641d8473f87c60ea2394c3a90e470a6c14c84488e1305e43ed81748c9b19343c844178f261a6420b869c8e030f843cc4295852e0a5422446f784d609c422646f1981a3072283c507149519662838a488caf141c52346358a0e291230bc5071485122e24589688c2b122c4b3461389162592308c48b12c5183e2458960891f123c4ad460d891e2562305c48f12ad182624789548c0f123c4a9449b893624fa302c49b1279180624d893a8bf3126c49c45e7893624da2efc00b125d16c628488d68b4f142446a45a58a12234a2cec50911a1159616388b48a07140c45245478a06228a282c505112d142e28288948923221c285849110f1150e28588748a771e1430045258f0a149223ec78508f914e63758794840308042fc87968a6f1d6423885ac8a6b08ac1ba45338f1a15e440885768a631e441c8821104bd14be2bd851b0ab914b600385cd0b62179a27dc4f909f61e9a04bc0970891143e22984690cfa117a283ca3f0002290226bc13f0f19130e3c5855f0aba18d41258435006e1e1a026c24d009a095225ac78b0aba202c2ad4473915a22bc03bc47300ee1e4a24dc93308aa24d2247c94f12a2046e08d8798891b25ac4b6813182621e2c2a1878c8917257422d895e85d7247c48e88f10fa623ca064c9070191002e0058919120e122400584a70a12246417588c711ae23a40058509058e2464175891b11fe240447888f311ca235428788c48913236c3e888dc85d7241c45e87c5117d002e29682eb0a12236425388cb0a0e22ec28188ab091a122c247849b096a12240058c1b183220ea005c00b109112262448856896b12d4430449b893621ba247c48f10fd122e245888e891b130c44e42eb8a12129c16385030a0a23b447788dd11ae231c46488bf116e229444b84d70922123443b887910e6219c175886489af221c44184d68a5b142425382c71206241447888f30a1a23a446b88c90a1f22d445687c1115d143647988f111b61f3446e450b8a16218c22888648a1712344334509919a115c46744a7858e141c45c42c78a12142c2538491091a2224445888310ee21e44398867058e2192285c5051131142628188a68a0f141c28284c31135141e28188a88a0b224400188928a07227c22988a08987122c253888c8917123c245887c891f126c247886c893712d424d885e896b12d42618c19182e20e2261c00b108d12d62448854894f122c248887a8917123c245886a891f126c247885c8937126c2538c17182a20da253c00b1089126e24488528923122c24688688917123c245885a891f123c2488c15182620d2248c00b1085123e2448850891b122c42c848d091e30446078830891f002c41f448d89122132245c48b091a304c6088832891b002c420448b909e12263c1884a80171dfc41e40098012202400544878012201c00544858012201400544838012200c005445d80121ff4005400780121f8c0054005800a1edc003445b800a1ed40034457800a1ecc0034003800a1ec4003400180021ebc001445580021eb4001445380021eac001445180021ea4001444f8f0a1e043d1444d8f061dfc3d0444b8f021e143cf44498efe1e0c3ce44238ede002a210c73f0015107e30b8006883b1854003441b8c26001a20cc611000d105e3078006882b183400344138c16001a208c609000d103e3038006881b1814003440b8a72001a204c537000d101e29a8006880b14cc00344038a62001a200c52f000d0ffe296800687fb143400143f78922001a1fac48f000d0fc6246800687af122c00343a38912001a1d0c487000d0e7e242800686fb120c003436388ba000a1acc45b00050d5e22b800686a71154003435188a6001a17ec451000d0bee227800685f3113400342f78896001a176c42300050bae2108002858f107c00142c1800e10740024239800e106c0024225800e10640024223800e105c0024221800e1054002421f800e104c002421d80061044000421b8006103c00042198006103400042178006102c00042158006102400041ed8012101c00541eb8012101400541e78012100c00541e58012100400541e380120ffc00541e180120ff400541df874600220e5c3a10011061e1cf800882b70bec004412785f20022092c2250009048e111800482430884002411f843e001208ec21d0009040610d800481ff085c00240ed842a0012075c1ed000103a60f5800081cf079c00440d983ca002206bc1e3001103560f0800881a7049c00240d1824a0012067c1230009031e0908004815f047c0024099823a001204bc1010001025607f8000812702640024091812e0012047c09500090236049800480c30244002405f811e001202ec08d00090166030800080af017c000405580ba0002029c0590009014602b8004809f0154002404d80a60012025c0510009011e0278004808b0134002402f80960012016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2240ed81708ae315c43c648b382ce1f5c0b5438d87360e343d248af956209cc55948ad96061af45824883800a11323eaca2503aa288a3e4c9f713a6276a3dccab10cba2aca3d1c6c70f4d1d463c380bb0f9202e21cac3950f311d3e10883448bc304641a1425184aa1ee4128429f83fa0a7a2efc3150acb0e4c286414382861e322a4c7510e9e1e9a286c3730fde0db2196c79703fa0f3c19645098d721ad43d344d38ce619dc25cc7a30f3511d6238847501871e1c06187b9017d129e044849b87d205c2247c17d02ed07562f081d50f1d122e1d4879a85b30b6435e8792884b110c222826384c61e4219fc33f0f310b1e1ce88868217114421240c982161e2a058c67d0cf2112a005c7d51106122c2478503129a126c2b2854900160b1c2538509125e247449888db0a1a032446e88db123e247445688af016212e43c340c9916a232406488dd123e22fc26940c991ae231446a88eb11fe032448a45498a9223942ef82eb11f515962ef82eb0aca23fc48b800b1261220e24689768fab25e44c44605891a25d2281c6050faa169448b85030aca24023eac92d0b4a2444483892b123e1f5448e45a58a0623f447d850d0a0b124447045038922152447344918b4a220c45985030a0a220424848b388e622ca441c8ab118522064658881088e220a465c7911196220c222888091971e3444180491101231e5188007146522f6535800514d922ee3ca8a79046e29ea45ccb3b05e62cf21e8c78b07a21e5c5d9873517690f465d9838117690efe1df8bdf07862f721dfc79707a22f7c1df8bdc87a30f443cd45b197fa121c5ff45a7980a002460345658a9223ac2d888ab094e231a2a4c5a70a9211cc2b2454991562312239c8ad08e61e1c03a88ae891b1e2c4b5848d0f1e15244b648b794be1e641098a5c915722f404588be91532aac55f8ac115622acc55287f31535229e0358062914b10a426348a3889e228622b844c913f082c11981ee8d4317d4350489d885a157a44dc7970826103438a489981de1132331c65f0cc50d865c983611729198e331844e883b1e5c20e84150e31125624a842908491bfe26a84ca8c071e5c3c885f50e3e104c20e86488a5714ac37f86029053046c045817086af1e342b983ff06ae113a38dc7970e3620a438e489787460fdc26e46978d2e1e4a1ffc78d027e0ffc2b9489585160a04226489387d22184448c0af01021132430c11310c11b3e5818b0505961b3c3c9488f8f1a04fc2b9811b07fe149229ac3910a690efe1df888d87861e5a1d7c3af0f35222e25985db09b509963c886f7089a00e4132488982361c043cc888784220cea2acc5590f1521fe3c882f1007e097a098c1310a921e3a3abc67f0f290f0e3ab83c30f3521f626f839f10f713ac227486f82fa05fc0c1844d04fa21bc3d248798ea61e5a43bc37b07061e920e6c7a5039a05f40ba44cd899a1e1a1e3c3c70306059a43ac11702e121be1bd827f04a921b60bf810502d521ae1a5834d089921a605280a708910c7e18f831d0891219e3c8826705e521963c985f70dca19ec312c7530d3108de31282370f211a7e3c9869d10521a7a1cfc4df073e136a431c6f7049d1a6634c879287770eec18383b28e2f1c5c3cb486182fe05da057c17102ea02bc42fc1810899217636586d1089d20de3ca881b0dc115be2c587a682d305943df8168827f15bc3c640ff87c60eca04cc78d0f2220dc1cc814104be04fc07f8099089914863478520901f1874225475b97ca0fbc5f343d197ba2f7c1e8875b0f2509a61c882688d8315dc40785748d7f1b0435f844e84c309843c8485b934626d242cc9e7030a27a2134c21104d1215e3c7853f0b892156188885387220db2428c6a10f251f1618387c4909f0c441c9836c909b1e5424f868f0dc1212e0d5878e8a8b1514424c5170a211ffe1b687ff06e1211e5e38483179120e63ca86ed1071211630d86e085972c0c1658b049087113c2f986a090830a3c1d7483f95aa2baa41ecb4908ba2d2a37ecbe90df920ee18883a88fef1fdc1d848398f2a126430d882f0dc120de3c8839904c11fc63f88bf28dfb1fc45f842f38dfa0bcc3c8483589321322419c301101120c6270880f09c510163c58559080a155a411c7910722098a249c49308bd20861e083ae902b0c1c3cb481187820eba404c79b07c21f12403c78b0af6144c2af41418f1a0e640a048058afa16043d3437989060de2401cb93069e2e521bcc379068e0e241d243d197ba0f445ef47fd8e760db2328c6511022193a3f8cbed090a2fba3f1c4430fc51fb626d881909b91f8e2ed849709b51f862b7881f0ae115563c58557103e15523b4c7670ed21e9a3e9c5fd0c8d1f163e2879a8fa3107c227414582320e4c0a247cd8bee1d4c38b41ad835a1e3a3cfc79f0f251f161de83b0835306a43c7468d86821fb41a145218d1a112a132c79104ca1fac130426584ca1e421f9c48507e5042e08585210f2d1f061d6879a845308b411484488f6f1e3408c839309ad1e1611887848f6b0e4c1ca856e8f6711542cf85150a21165608c833a8b2316442ca879c8f631e3c0dd81ae828305043c647af8b9a174c3d347ad8f3620bc3a646558cb6195422747ab86020eca265c4cb0f0d1ea618887a387c20ea23cec6b70f391e8637386e30f4d1e7e20b869d0f3b1aec22744cf899e) (ReplayFast.packedGroup 6 0x27622f2c5e510e627122f2c5a310e226da0e6c3b9076a07322d1c48d0c1e2692246c28b0c0e264a145c3d1091a2602018c00f001a114401f82290061018e22980a500d2018a140c28b0cc219ac14088a289271a2c23284530b4211ec249454588aa1c1c2d185448903179424045298e7a14a22f3c77d0cdd124624886048a171244486850b108e24921e8c4910bce1bc448743bf87a20efa47ec8fd077d24061e88900926323f4480492f97222e8a496cb8f174524ae5c88ba092532e3c5d0492796ca2dea491cb6516f12486593865892372c0458b491995fe2c5a48bcb011629245657f8b1492272b54576491195ae2baa485caad158524265578ac2920b2abc56248f98c262a5a283ca0f0a0d238e508850691bf278c4fc461593ca27ea306c9bd139d002e00589ae8c0b24342f344918c0a1244471460591be23e22d3cbf50b4d150e5fa8bf88147028c4cc400b8146002c4cd45038a86260a051c9050c0a185430680a30a06252a482c543130d240e2a189848b4f2fdc2d347f197d61fc21dfcbdb077d24065ec83be917f2f5c45f48ff97aa22fa1e8cbb107a123f65d783d091572eb445548fb975622aa440cba9110123de5d3888091eb2dac45cc8ef16b5196659c86588caf2cdc32b483d966a20f445c8b42907b20f45a848ef91da23bc59788b9167d23be41e8b4c91db2c6c475cb0711d32bc4473cadd11cb2b2c470cab5118f2a7c45ec8b71511184e52d86128c232964308460b94ae182a45dca530c1122de30b88bb117a294445b8a60917b22f453748bb917629f2283ca210a0d17e650f85f88b3b28742ce47d59432151a30bc8db0c2e231c50b87d5144d231e4638a3491b7280446cc9eb11af275446ac9c110e726cc438c9a10c1f263c303c48d12f9179e491850a891b211c246860f0c0e251449085e6891b12344b7484792161bc646f88f488e721cc23945b190e211ca2d3c6f10b4e16c460145a78b4e302a378c6f1108e16c460048478b4e30221e8c847178a0f445dd4847908e2f3a455c8ab17860f445dc48ab908e2f32440c88117820f445db4881908e2f2a32cc65911722d1a32cc83d16a9195e32b88b91689195e41e8b528c6b18d445c8b408c6b20f45a746138c2618d445b8a688c6b22f453b461391762a12308c6110c2622dc5334613917a29d2308c8bb1505182e3058611116e2992308c8bd14e5182e45d8a808c13182430588b714c5182e45e8a708c1322ec53f45078a0e18243ea8a2e8c13231c51e45f98cb217e43ea8a2c8bf3231c51d459d8cae16743ea8a2a8b3b231c51c45478c6a151c3ea8a288a8f231c51b45438a86184c05189490c15150e24689728a17142c30886090bf2251a285c48d12e111ce2ce88ab08e6151c2858543110110d621a80370f0d0c5e18b879891a72ef41ca8bbe8adf1c1c28c859f0a2114ee5968b2b0a762cac1718b2c8a7714e43c9452b8d721ad42b7879c8a4b046c10985250a5614ea394c79b07be1ca2468c79b07c61ca204bc77b0f1e0dc41ba8137012d040e22a812b022a040a3d1cb03160a1b3c3d1445f88a6118c22f46a18f261b0c35048cf88a6019c03148a78f320f7c3a7489f8002227a44ec78b0afe227243cc453013a020c031449588a2125234dc1f30f2608040fa88790d35212622a88488fbb114c04380628f53114c03141ef800207d418181ee8e07117436287028ee3114c249452f8a5e1e2a14ec79b053a1cfa0d9c78f037606ca3a0c7a90f35133e0558453010a0a4445344c98f0e132440984ce835f1e3c42587dd035d0eb61d6879a8ca319443c8409b88ae026a2b9c5730f1915e62bc878c87630ec43cd43a987521e6a19dc33b0f3115d62ba878c8aef15dc3c6455f8abe1e2a2f4c0010bd1120e24187408e331c643cb4647890a1dc2243c6470f210fe624383f8817f02fc3c344c7898e1e1a262c4c50f0d2336264878691971a6c3c948c9800207ba23ec08b08f91a7634e879288b3000c22c48c588ba1c0a324c6490f21192e32587909187115408142a185421e4a151c2a30f2522c62298062817302e43c340bb81761e1a05ec0bd0f0d030606087868f77114401846e18dc21e52113c005044d0cc61988796865f0cbc3cb433d867a1e621a2c3450f310d0e1a1879886830d043cc43a589060e9202dc00300b51d3608d85248a23115428841e9800e07a238ec71d0f2d156e2ad878a8abb15743c545578aae1e2a38fc71f0f2d099e133879084bf097c3c847158e9a1e6a300c7150f2d0eae1d5879a8b8b06bc3c741b183621e3a282c45308bd0fee2e2878e801300241fd43c38f2e1ccc1e187168147180405189271252247c48e82eb0a0a028c493891d123e13c2282c78701ca241c48688f70a0a169646d88dd091312dc3ca40a39162169448384890b4a241c46188b10146141447c88df0b3a22ac23985470a1622042a188710f7621ca461c5a5120e22c43c388f311ee028c282448991e223dc24485048147236c05188dc918307440da46bf96061afc5824233846608d422442c78f320fa43cc8119058d22164ce8583133d1f363e687968c9f1e4437c861b0c9d0c2e1858448828b014c02381448d9b1b1436687a69103220444245a58b4a24421dfc3bf17c522fe1df8be091631694489447388e622c2455c8ab118121be0c0817f089a07ec4378254916b))) (q (q (ReplayFast.packedGroup 6 0x260c30b8acc851711cc2d8828a8c1f16c4239860e940711cc2d886071405168e2d884730b4512362d8847309190f462d8847307a10bae2d8847305d51836005860c91b716c44c1847311b524c64698930877f234c1df490191a62402455c8d3115523ee46988fa924f250449349239282248a32bc53b0cad196629d8b290cb1296e4a08b60894325045b1449d893a12842254a59822e230a096c20f057504a6094812d0891295e3cc8a55823205da529c2ff0f312946098878a949f04d409b8448949b21644fa4a49844610e443e45b78f162274216857f149116d62db85b5089d084e1098798904b232c412869c94971e2c2af8a49903a1562523cab105022aca522c39902660db2521c033017527de37489f6948307540ba4a3f83aa1c2251ec271006a094a51dc91f09e22472248c79315b60b2c248416b8192147c0b54a398f1a176c2bc4a3791ea250c2254a358f1e04bc0e781b094672e7c5bf8b8694631e2c21485d10aad28be5c982e5172928b63c781d101421712515c4730b62123442d85a3110a2632400c36f10020dc2514c2e30dc1289e136826f0f49289637b820704cd1efe3c380bd0f7e030221bc437084e042a511c06d030205aa510c78d039e287e08c8142943b1e444578abe943722bc55d4a1986be1e624a1c7970ea617c438b400b8b6225e450c800a92832d5c18b8b588b632504064894288e71e2c23984350b61286628180a286ef0e441bb443f896210fc2154a17910a25ea508c7990422283e1c8833a85cb1cbc396844e85b70b6c17287a4940b12c421f810a9403247c072891c93f717bc38b49f9895a12c422544e189c20bdc26d49f788e21a62409c81310a127be20d8415119527b6227843b10f927ae1c9837693cb1e3c09781d70351278e3c587330a3e15521c0c3810f2d261e10688c88fc31f843c644f590d61a3203dc07b130d13ce27a84f30f4d266e4e7899a81a30cec1a1820901a2113248dcad115d22bec48d49dd872a192a4ecc3e1076520363c5857b0a3614bc406855e93031e3c0e7898093af15ec22749d58afa15ca4e7c3d706fa13720a4c99d0292267a285c885131a211a1e4c38707920fe2248cae315ee2c32175c49105d6142a193c3270685271655d89c3951e2a922c9c99d0b26267a4e0c5d10a6d26de5c9872f1729012e05f804b01750b4e58182d316091fee1f4821105761fec162452b8a5623143d347eb8f320cfc3f58342936b2dc45c349b3933a163c4cf49af877a0eca42ecb0310ba2c121d1c3a306fa1a724d2c84908950fc642883f10d31268e107833a934301f404d49758f322dfc401892917162e744b743ed87da1e624b6c34912d91c862fb87208a27144c288491b923623bc4908b231246195c4ba499b912e1a724ccc78d0af615e42b881310ff9265e48f891d132703cc07c844c93231444225498f82621e2a4c4cafb1621261e03288b0930b2c445914983949a07fc5274981825e06a24bfc39106e925f60e881a892ef155c17d855c92eb24a45b1896f12e72dd44b8cb8b17390b6616c844c92df24c447d87f111fe150c37e85a692db0d1c3d242f985f20d4c26e496b82360cea4b4c53d0a82112a4b3c9c713b525961c9895292c7119428244078e2e101c38f496189ca205c26f48438f261e7c3ce846f1085257e274847909c125763cd83c10755256e3c985f70ec61a624acc47b0a09255e3c386ef086625563c384710ba2131a4a9c12f06d92546097839906d922363c781b9038e17121e9c3d3111924ee1f48119116919a63c9846f1275199633486650f4d253e3c384e908d6132a4a6c7970f16147c39a871c8403171c42b41ff840207fc3c947d982e61f640ba494b88461e9a4a4c3950722121a3b8c5f50c011bfe3cd83e3091503f607e80fb0f4915363c384670dfe1dc2087c17f021e1f1a2a5c54d0a96112a2fdc08b0112136a2f5c5eb0bf617a24a3c78d0e6e16042b94945839e06d21abc4870c96103c1ab442b8856042a181c305060611223f3c1d50116136a127c24f0fce094a49fc181010205ca49ec79308d21d8c49dc7930bee23b249cc78708da13a4265493789661e1c374846d09d2172c26544198e3a106438b407780ee1e1a3e3c1770f8e05e2185c309061524d6045847b057d24ce0f988c8924b083c464482190421e6a0fbc1f711910c6e18d831908911ea604380670f51243e01981330f7517fe2ff879907260c54474490d8956141247ac7050e0e112a375c7050bfa17a2171c6eb05c61e4a477cb1116260b2c57b8ad915c523b63c986e50d3123ae1bf82ff0a6923a63cc83e9022e0cea473cb6d171123965b68b828c6b2d74598863491c32c2458e48db8cde2be246ccadf15f1235e56f8af291ab2adc56648c78a8e2a8245eca8b154122ee5458aa68fab1f5445d48b993da280a45bc9ed141117962f289d69147270c4eb4873938627722d1c5a3136921c64bf899685170a2c4c8484792fe26423bec77d172e23d45c0477d8e7a23d45c2473d8efa1cf44778b5e8efb22e45b7473d8e7a18d44768b328e7b1bc44758b1e8de31a2c4748b0a8d1719bc4738af48cdf19bc4728ae08cdf185c4708ace8c2f18244638ab88c13151c45e8aa28a8f19bc2a386090c2e2952337c8b71519151e307854711b6286a307c60711b22812303c60511ae27ba302c5e511aa) (ReplayFast.packedGroup 6 0xfe258dc9d709692c5e3ca86e50c3620da556c43d0cd619222bbc5790aee01241ca825e8a232ab42884b158f2a1b945094b0b8bea014a529ca530f252c26002844e90df05044374b0786ca099a580c799141e0e44564c0c7068929b623d84da94a729b43cf478180da1e0235bc7930d6e294a563c1d102e1283e5078798955b1e6408d8a0e94e71c1c42445458236151250ac07d155920763cc81191039284e3ca86f3108926ae08d87c282fb060c0be87a49323046c27b450f8b42143a3dec17f02261f0a131c79104ce1ef4131498d81162b124bfc59f0b42112a493c2e714e5202e3c681cf025e1eda266c787099a202c49c4827942a034450940a3924e028c3ef89948147028c4d547df933a267c4c687df131513f65648ac705261d5c3c944f791ea26420b2c4f709fa113a06cc16301b205923e2c31514b1080e10188c88e330dfc0fa824c8b2b1e641f08594895f0c444bf44ab8f2e1c64413871c811f1f143cd408d895612bc225405d811a023c02e809a95ff1e340ea84430ae506ae0d5878e95f31e4c29c869c92fb25f43c74af597322e1c5b88af3907a2a665868b0f115a2bbc46b4a958f1e06ec434884a95271e2c2bd851d0ab9295e14987930cf61e52529c5f5102513363c3846d09d213324d6c78f10961f3c0d8494b8f360ef454646158c2a274c4ef4923863e0ea2490c7970eaa1c5a3b8c1bb036915463bd884a8a331e5c2c0857d0aa215ec3d0844f0e4e1dc2210c79b0f2e167c28c87550f5a1c5c38c84211295128649084a08cb31964250460b8cb2248a2cec59d0c15249e05189ac89431284493461389422dda308c6111306184c54c46578c222a522eac6111525162e5928656838b0b2c3c9885d0b1a162c3d140d18f1607142ea8786813303443cc403b807602624c3c015130d29263c781bb0b8907de1198449061607da51bca370f2d0afe1f480810e12024c15f49598ce211a44ac43ed87da295a21fc541087d25361108a488e771cec52983748dd70dfc4a6420184021e3a344c6890dd524362cd84691219243e118890e8bc31e641f085e0926708bc18989328d0f1a1c4ac48258cc222543358a5c8fd31fa43c743c9904a1e4a16fc2df079121c6481887095e31e5c3a9841895db0c4c18a844895d71e6c3ac859f0f5912a63a9879a835b0c443cc40a98f2a1b8441b81ad095202a43c34ae18f0a2b7e1bf836e95bb2c8c32b4ad7888604fa56ac0410f75261e18d8986888311041ab4acf83aa06a2566c433086a0932565c57f0ae92b160e887088a27148c289430f81821f2c05c430d861a0c3c2244ac3815602b42244ab99242248a55bca87151d111614282890f49012602484450f19017602e805f02cd2ad63c3806d0185296e586883d94b62c8441e4aaf8e4a2e52047c08f0126059a046c08d0122059a556c021003207440574aa78f0e132c40584cc93af15fc4eb469587261e62349c6930d2a1c5a551c40b089d1e06010801f0032217c3c04a8381162a0a550c021003e265c3c38a3a946728cc47d4985930a195a144cab105122aca54fc5f10bd110162028654850b2acc1428ab08fe72ac43f98ab291c3238431a4a978cfe0a3c3c9480f8c3e203a546c79b07561fe41d84a8b912a2a263c886f90886192a537c78d025e29ba500c6f909b5237650084a911ba0bac4838a3b014223c41e84a018f0e23cc24488dd140103c64b680f101ee21aa542c9db13e128763c388f3140125ce2508972915322a450e49f78eb227da4d0c9f70f251e063c089a090bf05fc42f4a838302026a540c3c1076529fe19d8101068529f63cb851d0e2d1a0e3418687089529ee019824c87770a3c1f183ba8fd306c43e581a884c31e4413187e904c107de105828d03ed29e61898924821711042a08429021529de17186ed049521d61f488748b6b279c2da89e890c70dfc431424f86fe093a14fc2e30dd20a7c3c94a75813a027c2244a7385ba1e92538c4a116e929be1cc84d68fcb01cc43242a38fca0a8a536c46d089d20763cc83930675117e3cc8393068505061ae879880a720743cb403b8f221e3401d839904c2014c0a040778f260e8c22f407580ea01da437c2e500061132127c24f006a21ba40ec719103a1c7a535c003059e1132431c22b10c529a620085748f8705dc3e18172821b00d4170810c94cf00d422649fb8f2e112c47a89fa94cb2a6c3c88abb157a1ee454388bc92b312b44ac4a638176023405e49d58f1a17644ea473f8e7e1e6a530c4e910f504360fe837f0499038e22184de81c3038407187a4820b041408688c292670a34107893294bf049422644478f160dfc3cb851f0e6a155a024c049088e1e42500c2eb07a22804483424b84961fbc1294a5d88b6113a409c7931026232a4b7c77b0f1d24be4698b8d125e28cc4b7491b91a614ec4a08ac115a62aec48d497591a625d2504c8d312dd23f646988fc924314ec4904635928214ec31a48f791a623da39ec5b1128214ec23989830e7a2e2241ec53b1079240e2d889028fab260c3ea45478b62260c2398547154d182e4c1860a8c0f16c42398607141118464c1861091f3260c47c45038b62140a051c5b1014519be23989830b6219bc57946098b62260c2398608918f11cc2d88983118d17962d884730bc918162d884730c091a2e23989830b621a2a30bc4730b62)) (q (ReplayFast.packedGroup 6 0x261a469c29b11a52aee040817a930f1c8c4c3844888b72aec568425d88b6059212dc25b04ba094213ec27d02f92ede423885a846f08dc3ca4b3f95c62bda113c26b044d234e04282ba916b045445a44fd9552241441f8a8715de2a3c27e8aa516062c1446986d115622aa4482883f150e2bbc54784fd154a0b4c59f88d28e23216c4e4470f8e221c3c34c4b6d8bb62b5a52ec85b114522fe5818b0505a6297237ec8bf0df923565b688d4976b22f45a088d497672a445524a5d8da2297209fc13f02e52ec65528baf95ee2eb655d8a5f95a22b8a4e8c9d115a1139627483a309c9281e503859c8587216c4e489da80c30b0c0308a5e9757082c464497180c21bda186c30d135d183e30787d48efb25c43be4a998bee1d4c1f8490f97262ea45ca475b8af614742ad409f95ca2bdc54c875b161900f601e809f121d1bc637884488f7700cc3dd4b5d8e4626ba58fc1c305ce2c7a3b0c0a1037623023afc7610ebe1e9a486c47b12192c961da83b0963b22f446a40b78822103442840b5816e02d41264ad393ce06344f440d5835203544254a6b95b22d72534c4730d162bbc45688e080fb01f4226432f820e230a03bc077065d129e19b84a68ccb2ac43328ab2899310b427584c8865f105c22741c9865e1e5a0dbc1c9036e06c22acc78b0afe10b42ac4a2b90ea2b0a50dc6f90dc1271654e8791150e22bc4e24a098f3a11b434f41b5838e06d2501c2d3089a0b3e58182cf1609274654e879115222a9450d49b196062c141698a6b10b9260e2fa8a608b1f1adc52945898b12163c2274409881229a24bac5f10d11185e2ed8616832b279c0ca89e8902f205c27243518be2166a17bc2f706a215ca4a0c457089d231e46388d4925f1aa4526491b8be22682488c661089d23fe3ca86710de61b82413c8e108e61d6e1658ad88de31c8c44f463591fe1bf22d8c6e90ce2126437a86e089fb13f43ad89108b4b1d6c309892f12ea2c92239c4fd0b4a26c44138635130611cc2d886f11639234e27e875b123522064d885a514551df63ad8a088a7713f44d885a5104e234c2d889410a76260c239877d11011cf627e89b10b4a209c39e48d589fa23522a3c9b10b4a209c2a346078b4a26c4303491389fa244a41fc4fd107d19be27e85a51362209c33748c78b4a26c446345e58b4a26c42f246058b4a26c4302468b89fa26c42d288270d150a2e2d2828a8c1f16944d8860e937b16944d88a028b4716944d885a2891b169424642eb8b4a0baa42dc9b110b518364d8860c801726c400589bd13a1236e27e89b10b4a209c46d47f18eb61fc237ec75b0df92b4627e8ad0937726c44dd49b9936226e24afc4fd15a5134624b8a6109a1185e24b86fb12be27b2304c9b109fa169430488d50f92185a5d4cacb08ae0b923f3c11302fe21843f38172974f046c50842018b3608025d1c03501712e0e0ff82509117069c4458b8307221432445cb83111520761f4881c9117069c0d280a1014e1e543c886f90ef61ca42ef878d0886222c04588749743110c1cf8356916f22dc2ce413f823604fa5cbc6f9162d2e4622686f703e2094a596c10716592e3e37c80e297130bbc0044b8582321f1a5c1c315062621a25a8c39f166927862fb8b508f932a6c3f98a9c833327843e44195833206542264a4d8f2619c4374869c8faf274c4ef8a4c865f0cc43eb832e967b2e1c5868b3c8db71b6c36a8850970329c45c54b7b8c42188c2254b79886a09325bbc7a110a129ee1708a7a96eb1e3c0e88ac30b892d8e1708b6296df0ba40be4b6d917a218e45c87d4898f113401a8862886b10d43c54063810e0a4403142ed8dc20bb42634b6b889221a439187dc96cb031c06987c696c700d412b4b618946188c0854b5f8616293c1b74b5d91ae23825adc9e7031227a25acc38506e11a0e22586830bd128762d28907147612320bcc85f02f10f462d283d114392c9e4e489db164d21061f18840958f02245634b578baa2aa25aac3e3051e20822cdc5990b36112a416c3071295064637b8191144d1a5e3c98697105a232a1e8c3d114752d4e185837496a31e4c3728850887f187c21f4b4f86fe0c1c1ba4b4d81c203f426f4b4b825e25125a4c07500e6232a3b6c79105021942240c4810ed92d1e0ff81fd13ed297616786cb14b92d16558889515651fd604487f4968716744f88a0696832ac459fc82515650a361468448819f033c2264b3d907a2dc23fac2bb0fea0af259dc491107927de4fb87928b3b209c2ce47d5904e1f522fcc8270bf1238e41388e28a0f209c2834609904e1822463c827118d185e413861694bb297422649dd8722277259cc78f039e06a259bc7990422229c063833a966b1e4437c8356966707fc192871f07a60eca33fc20f0f310a4e149867f0f2525ce02b817080b3015c02c82ba80c30b0c03082ba90731e5437c88388e2b1e6c3ac86730e291ffe1cc87fe92232a3c55588a9120a2b4c4888ae7122a2bec55c8b1112522b744b98a0891532aac4544b31853602144674b2f915a2bba596c3cf02c52b2e0a08a19089910f63c6843d15951c6e1c2837f0e352cae3c78a350f962602220c78d0c4611022cbc99d0b2e267a594c78d0886176c1ff466b956219ac5594b2790b227c2592cb6716e12c8e29f878a96430e141bf860090df28644374aa392ee2a8c2ae4b1f8772) (ReplayFast.packedGroup 6 0x3942734c1d97e61e2a60dc78b0b9614fc2db4c198f1614fc5494c178f2e147c3aa8418982b23d43cd48798ef61e52034c06910f1304e28f87550e3929f642f808b0e111f46208841b0c911cd63ca82370456286c3c8471f94fa1f4438f42bb802e004439183e305750e0639a8380976f0e141b74b7794a20dba32ac7910c361952587c98b0f1a1e2c4bc8885176d2b26564833a96031e641088b00823b0474162420383e2080a56ac9bd140d1f4e37987d2850f2c3c41e427f81121f62132c7bd04c906460bf8181032209fc143844c84eb09d40be49f78f4e1cac45349218a3e24822eec7930cf627da2ebc5d70bba14224c8c50916ed031e4c887c280c3031c03043ad8f360f7c18d83ac913f0c7444f42a382522b52150c79305460a82265c78708e21ba4265442b889627e42154c118092110c29842a583fa0a924dec3d1120626544d38606903b1e641078313103920363c5853f1019158621987330ac11816302879488db1bbc236438b87160dc24cfca0b0ec227f249ec9d313791ace37d84790d6522c611b861b095e1e4233ec7930cfa24f22a4c793119e22c43c380750dd21a7a0a4c06b1161051e4ce899f0f1622143c68149028d05760ae89ac832f15240cb4c0f8f1e06ec51644c5949e1d821f9c7870dde10cc26243c5878a0fca606c1190935302e5de88d68c0b19c43024bfd97fa1132604ca61154d08161358204980f20fc48a4c0596de099a0c7c26b04e2063a13cc85f04f205f2522c7950ef61e6c52283110f31300e2e3851f0ab92e5e5cb8794831f064c0c74a458f2a1dec3cd86ff053208ac5224205840a099a3aec6710eba1ae44f04a09936e28245174c018afe156a5ffc38506e91f36399851f0f992e261f38b8880bb217c02e844c97fb01b404d4bf98f2e1ccc28b87070f992fde42f80f702f9117e3cc811908bd01060b4844900821eda0a3c1470899131e0bf8181098d191e41e8baf161907063d2817d0382059a0cbc6470f4d05a609981688327065c0c9844c97eb0c445734bf392f2142a59bc79907be2cda557cba511f521de5578b9287b70f6c1ea887680bb01b402e4437886e112a5f8c79907be28425f7c2b50566097a5f6c04904c11f061f187c0854f0a9c154825e87bb0f745c44beb87c204640b84a5587c22952522c6ff05362912542c9c7150a281a58fc383163d142e43889a70a1626a21d2c87707492cc60508b3097d31cd41ba410982fe0422522c399148a0db40b4c12b089104260848168966304bc0eb877093e30c1c1ba45f993e217e2466c5d5166110be3c3842f09d623325f2c3d117c9209e55f89128cdf19bc4134be78f722a1a5f2c871134d18de2fb863694a7087c42e45f38be6294a168c791153a22bc168458d8f3a163428445f38be6204a5e7c44314012ec63ca8bce91db2a3c5d845ed8bda23b25f1c3e30e460eca5f0c6e914352f7e35689488b3b274c2ce4bdd8bf218425edc443073d162e586858a92bb0a3c4ae4b518f221e342ed86f916a12f6632b8aa887ef0fdc4184bd7961e162a16ec2dd02f91bc618f86f08d470274224446d88da1aec35140ff851e03fa5e7c4b7179d286e24c8a1a97ab0f4c3a98a8c979f1be437048b587c622d21d5c3d30ea60eaa2a1c5430b4d2f3656188c090230a3c4084bcb88ce1a622c3c2f7089d059648f8165123916162c285870f4d056e0ad87a496ab0bac4234b3195522c9655f89b88b4b291c2d24b1783aa05c2506cb73170e2e7c47d83bf0a8628342d345a595522afc48989150b492ba643188ba81fb247c07e891c95cf0f54592448f838e123a335c45b14be19ac45e85b510c5169655289b908b62bec2d246058c0a1e52506c6fd11ee2e645cd880316ce239215ec8d915e504960928205057918163798b1680b700e402d428395fa2c4213ec9bf0c0a2164431419182fa0a0c13e418f8322063c51348e3844a087c5294589972621bc5ca4553933a16244cf4519887215ca17dc55305f61462308c8e30c21141e283861091f3238c47c495f8a0e23e22a1c7f10a85244e4af89129377257c57449b992be2b9a051c0a3137517e650685f8935326a44dc4789870a1e22220c4410f2115de29985768e2b1c543cd492392461e6a264c4c90f0d1d6e3ad878a95332a643c9481d903a1e62556cb550f3522e655687908d1b073c57f45b18b621e5204ec09d1661144e29e851289231a343cc409f813e12423eac8b90fa92f2641e88d91619058e0338162978f247c48e818d132d26f64de87d480e301c404d4bc582e2017c0bb4ad193e222da4c2cafd1309181e4e98b2684fb09f442f459d8c0e167243ec49f0946112a40bca61102e21f23bec9290ef9216e42d8872957b14e4170869e9173179442c88b88e2b25fc38a4a8988f620c252fcabd15a127164e28a5e92e308444b846558caa2a22049c0930579097648f891d04ba265a5e1c99b0db20e7a469c2f111a52efe5df87d4831b00140b2418993ce27a42da818d0312220a5e0c61317152efe52e88b8977b2a1c3c88a9d115e2c72488cab1156619ac4884a65948e2c723f9cad10fe62992168caa508b50b365818b05059a0b443d240f581ea03c22d2cb1115c62b7457b865914b61692505ca0b0bf12eee36c899a97732e4c5658b948fcf1ef43f3412d87be1124391812c934f269c4dc42298452)))) (q (q (ReplayFast.packedGroup 6 0x74c3d2445f87a220e447943c588be1e641a0833f02361f3a0f6c1ed02fa0f1241dc1bb0b891f3e1ca839113d61e423bec78f0bb6215a2d2c7930ce221421bbc22b06ed14a637488fe89fb15fc22c42b793be27d2149c5d90bc61e9a015c7990f360c44294879b0f320c443c7802b026a04dc394402b85262a1c4ff879b0ed6002c3cc83110f1e00ac3c5888515020e4c4c589790a0626544d389cd0c2a257c56f8b670f2e0f7c1c88a9b0f222b643c98ba516fe2f4c3ca8b19096e237458789c90332282c2ea8aa9120a20fc2d28a07151e13f455288a9115a19c44dc89171572274c39f8a8d17aa0a6415b87cf120e110c3be8799022e29640a881728efb21a43c388f10d6e28ec3ea88bd14be2b8c57e8b1115ba29c43be8b93136e0cdc58b88168f9f1f3c51545a593a62c9a27ecaef155224145438ad90f262dfc54784fd17262e544db8a1913621692149ca810f261e54372879907221e4430d84b70f3620ec14986e10df12c563ca84b70ce22c52015c79b0f1e1e643ca8a81072612dc11b83910f220e543c9831107be00ac5468b5b0dd21e1c3f480a103aa2f3c221808b17d6046c461815102e52fae3f0878a805700ac3cd83110e512d6e3cd87990f2a20ec14984b707221e4437086f895031e6c3cc83110a190a5e3bd879480b301dc02c86f90f29016614b879900ee0bcc3c8821107d201643c8831515da08cc012853083cb165c0f242a18f260a3c1e082a092bb2d0422d47e3937e216430745bf95da00943db40778f3201dc2df83110f3516fe3bd87948a970f8c56344d785de1e920d2c457073e1bdc5f6419f87be2a02054c83b0f3501de26b878d034e06940cf854b0f2221e43cd8a8d07a61e64445883b07be1e543c3828f05320a4c3c985c10b7a1ba428680a9072a308403b87e3105227aa03bc7930f2a252c3cb848901422b0c3c3845518361ba46148b7b0b7e119c03b454b834e14341c887988a5325743cd44d7834e14341c9879888ff14a423f4297834e2d6c14b84d70f3110ee3c8822308760d4c32444d78726143214bcb5b034e0694244878d09ae1e6c14b878701421e542ed850d0f320f841c88791179e110c23d88290a950a5e26b879b0f1a30e45ad894b17d60f8c14b4beb8f2a1e5c3c986710dd2306c5ea858e84a707fc1294a55910a1e2a26bc77b0f29033e08c84d714aa2fac02f80ce94271e543768a12987703242ab4c3996b6069c2868c390f220e443cc4c3996b6069c286839518720e4c3cc4c398b822ca261bc79b07c20a5a614cc290f152d6e5ad83110f312d6e3cd877b0f29158628e856096a30c4c56148b78bca216445b488396b6220c2da494b92961e54183877b0f35252e3ca877b12952b5e3c8878d08862d424f5cad70f190dde1bf837681e70dfc4f5406f81e601bc05c41f780e62cb40fb4c35820e29624f1c78b0b8e278a2c3cb290b0d27c604580891347176c2598bce931f263c1b64353873e137c1a9844e92af268c3cc494190d206aa330caa508b6198455947ff84561ffa151cad305451ed63cc8389068e0d022a5c391072a1ed42a5862107f1229e3cc83910622229a3d5c3df0f55226601080230f2208ac37b82070722098a41dc3df1075225e25986f9073d206622188968fa7021c60646bf839e3032341c67b0f290fce3c389570ba211c440c83f28bfb0dfc4f8438d8f1610cc4f142a38b6a000c5ad844c83cf08cc1b6415b814e00cc151405180a2048c44c815a83cb164c4a0814683bf079c0f2838d07b9056e0ef815a87f31f4c3c841bf837e0fe216cc44b0bfa1a0a088c6bf00060b62067c0cf0222113227ac79905fe13d205dc8cb102601d405d4c3383aa05da512c08b02e5258e512844c9243258c523466b92421e5a330c45b0cd619845584c31907a0b2c5864071810201c2162c21105e20b12617c6ef08661ccc31b4c138f360c1c4a54c09862a0db250fc303065d1536340854c8a0b1e341c98a1e88ef1e1c37484671811118623084770a0923a63cc821111d12fd6010801911252be61e88b0e910322043c5424d95f207fc1264b798f26087c112879d0ce6232a4dec239044a05924c8c4990dea20c23f5c22b16f11dae05189790a050fae3cc83eb0ed51f0e4c887928857203c21545f38f261bbc2f9404180821e322d1c5a313790a8e00882a281a71e6408987c301a61faa56ac5a315a92826504879297e72fcc3c54aa38b962a8a573cc130f2d286e3bd8794840b08143c847c18f821e6a4f0cbf50f35243650d8794902320443cd48e395ce1e6a3fbc23911c50ea64f08792852f1e6c3fb83a880d30a5c034407b8536029403d489f8532227a3aec75d0f2519d633a890c85b30b64581450b8a161e2a616c01d0032051a4b1c023003e051a09ec11b027a15d21d5c68f12c5097e01b80ba808f099c023825e83e707fc0f9879307561a62026c37f009930ae1bf83748c4b07fc0f986250f25120e13984829853172c60c4b5f86fe2d7a613c4e9154d213e0b4884e92e325c43c84c258a3a12d24b8c9710422099a0a1c9d70a65033e0a184d7019d308e527836c984308dc5db437d89d20df42714c1f81a2172c2e243418f320d143ed83409547034451a42d9960a0b4c16c40f5982e2a8a078ca61089e11e427140ef81e203d4077886a89af050c02284d683df083c0f740e589b6) (q (ReplayFast.packedGroup 6 0x2b4c4ca89a9108e25ec5aa480d8f1625e44428be48c4b25e42e041b38c1a06ca1d6c62d0c5e18543eb8c5481d300440ff862501d21a641e983ac834b06943c8477d958226e23b5cac113751bbe56089128caf2afc4dd42bb8cae0aea376c657155517562ea82ba8d471754555464f93e6281a319c76b139518c63b589cc80171dac00540a38146272a317c0a3139918b6051800a8c0f220443945c39102228a2e0c88113910f461e888708b7b0f4448142eb85d621c20f9c385072a0dd2075c0e901d607ca0f6c1e303d9168e2d188b68957258c3c8431b802a0c6a094c1290f1d10ee5b684aa83c3088421d40f385fe03ca0efc1e103bd0b665bd82d88b77004c50f4477895a11da100c2010f1d16762d1859c8a531df43c7450b910e1e62283c0891589139e294879488c320ec3c7445f895a11821b9c4e70f3508b6416879a82b708b40ad427f87de09fa187c30f0f0d06b63b581ad008627f41b941ad8f2a206c3c8803b00fe2a1c4bc850b0c5a295c3a0879880871e2c4bc85030c62211c01d85c10b761e5403f8a870f1a06b43c8845f120e028c021850704561e6c1838adf026e04d446845078f2e0e3447983d1161e277c308878b0f361e343cb851f13c6141c315899f026e04d431786a314ae30fa22fc9790a06028c3c5884700860bac58789df0c0e2f720d6c1ad12f2140c051878b0c62211c02185bb0b8200ec3cd807f150e117c47983d1161e277c5ee89d3164d117e115878b0866111c2578798835b01fc54387950c3616ec318878d101a1e2c4bc8503108e028c2e085bd0b8600ec3cd86330c9e2c3c1e888f308861bb4219838d0f2e117c59a8799035a1e6c1838137026a1ca2327c0430f36277c308899f026e04d449146338f362b5c0d68137026a1e64188872888bf08e422f4631948a27d43c8462f8e821e62316c3d111e61bb442245ed887225822abc39f0b0d06b61ca81ad0a19141e31986310aad134603b86f90f2911ae3c9843f016217b4225445f88d613421b9c0430c9d016618b89650f3100ee01d877b0f2900ee3ca80590f1a01fc543878f025e0dcc60e82eb08be2374483879103ae08ac01d437393fe1dac021850718a2282a02cc05912de1e520d9c6150ddd01663ca8c4f120e0bac0d98795189e01643c886f900fe2a1c30d84430c5a241c17580a7014a01dc44d862f0c621e6457683730cd61e2a0d9c77b0365226e30d882f17610166627890705d6240c0518bf30086226c02c89ff0a0e3144505489b8f2a313c48382eb0ef606ca327c50718a2282a316c317189e241c175890301461e54316822b0ef627fc4a88bf3161e315a316c7950ef61e2c3ca87910df201fc543861b08860c5c21f87990c5a1e5462787910df2110c18b890705d601fc54387910c3620bc1b98bb1036518b63cb851f0eaa1c14383873311ea27e44bf852108c2211431686330c9e277444d850d13ae04c42ad437386fe1e4403f8a870c5a18a44ee873b06e606cc11781a1014a310a0d9c9ff1206028c4bc850b0086141c50589df161e073c09781b298af277c0218c559416141a629c30b15c11bbe3778506989f313c6074c51939a1f5a627c77b0f292cc64e9885911bd2b4e175890293eb1e5409781bb128a1be403b49df939a27240cc407f93be27f44af876b00fd0ade4e98859056d277e4bc850301462b4c4bc85030146274c03f885911f227d44ef89cd0f162cc44234ad3920e0bac2858043139a1f5c47c488395a630b42cb888292470f8c04e872312451a8e10586a280ff274c005885911bd010e00589cd0c2900ee3c882eb120e1e3402182f100fe00ea626c67b0f2924964d7879686370c6c4924c4b810e233a624c4a50f2920561e98753102a0eca623c67b0539311601080190376217c03688b29887293c3f44c41846e1b82067c78d039e04bc0674c3f8f2a1bd441b477d89661df261ec0370aad29ee53d879a910f0f7c44343fb90360fea61cc85910c52a5e18b850c8fe70b443f9845a80e30604164807094af2a5c52b879a986f1dec51a4bf18782297e18883b2917b116c52f87c911792fb609b885497d707544484b6d8f2e145c02985ef089521163ca86f9108918a6314862d0c95290e3c3807305c206ec5214b5b8622067a59cc1ad17e12c5e3cc8aed14212be603983c6819f1e343cc8393019d2aa606885c70b891b1e58186c71609067e147819e94df1e340218a6e95031d043cc4a7b862230da49cca9d0f2222bc48541dd83ba002213bc27704e924260ea8b8e81b7110c06d462583ea18943cb407f87a223c4175807f120d24163ca882f1219211e3c6898b110a28aa377c7d71415102e20584030ae91ace0c28176825304a459c4381870214d2347c6bb0d6517865b6878c88c31a3c230405980b21e62217caf911450c663c387970dde17dc49c842f080e113a0d3c01700221e6c18c872880b308ac1c88059034e0db22cac047089904063c584291495033e3c687990bc2165408080ce89cf0ef418083b08577241448487c91551082e178808904160aea06ec3d1108d036e37d84e680ff037403f80da945726544d348ff845e23223ecc395131d14e6342879482130f3c08443f5846229ea05dc79310a214e405d413f8fb204fa1d0c3a107ea20c23f2c0750fc922a61ca83930f1a14fc2b948358f0e298441a47cf838e) (ReplayFast.packedGroup 6 0x24cc1818a4f04620dba2c5c9170c16162c4954c6185962e323fac5bd0fe9184e56e86590c262f0431a8b9d18bf23942a14c5d8c621f5a495cb7f0f321e5c5b488031255316e5ec87a49717245c5718b8a986b16ec2a14bfb951e1b3c47789309623245c52d8ab916e224b45c38b9f162128364968a0c876f0edc0df438b86f60e2a287c4ad0a1d2ad60338b6a94cf1efc55a8a6697af2c7446c4bd385a62d025e8c97907a12e6e51381810b2d2ade24c8a12886f27e421b47b9917e262232bc12f0ac90b5e32b82d70d8d1e96413897b05af1ee455b42d590062d9a113c22705aa0b5c3d2411196fe1e645ce8b9f17262e544db8b8706be04425c6c91717170a0c4984b138dfa235c3058bd7125529c65d28a709623169c5384b0d877e150a57ecaf7189e2eb257dc97905d529c65388542923324b448c49018c6a2402538c8fb077d20f65b8883c93532a6c3c8890b17ce17524cac915131224c655c8add125724a45c089198c6a2e74480c54311cb23ec2dd48df91ca2e6a309c613125522ae3098b8c90e729c4495483d94e22e323f8cafd16251bf657d89188c5b2bec589460d8c1a237a30ac62d0c2918d65e889308c032f4448045bb97a218d22d3cbd3126114ee5e98900877f2f4c31a400b8a7618cc281899501ba26a44e3819914162d5c5928afb16222b745388b8b13b62d0c5478aa508b62b8c57b8b0d107a2dc45c38b9f11561bf4005861511f2175441f8915157224b41df85a70fe22fea2c6c77b0f35155e2ab878c81d30054074449f939221ca0f6c6b50b1907ae0f581ec875718043cb43778ef61e3a13bc49f075509d613b827486370a6418d41e385fe0dda0efc1e303bd0fee00785ba852b0a543c343e787f61e3a0eec3e703b9083610687988c0f17043034a9793922a5a22fc5a108bd0c161828c3482b700340ad4aab95560c9a2e0c3d10b81283e109833e92bb20fc48b492192ba2b8a151c35d0e5a286415146018bea1cb430046eb87de283a332c6f514d904ce3ca81330ef61e6a099c7990aca1e6418887950ef604ac09988d0890b111424286648b27164c49040f581ea1baa415c4130ca119363c886491056193262ccc590ef61e52598c00b166113ce43b89bb09f613ca62cc7990f36316414c829b18ad31663cd83110dfd315e0b4856496132a1c4e149a7934e218a3dbc04908861eda4b1c453130d165e2c98597161123be57788ef0d8e2bea367caef1232245457d82cb15b22d72363c65712c61daa0e2c6cf0d8e07124f4c87713761e9a2c2c9e90fa907162c281c4864f2a6c3c88bd918550c86190832698ab2a4455287f298a32f9c46349e99886008c12e434b88b630fc48742098f3208241a5833c830b27a40c289e68047008c0108b44989f087c1108910988708e41608910987f006400d8b4498572c945f38b5c96132c240a3409f813e20f2279cb93172a21dc517872b09e501be0378786983b2d1458e4c038bd6113a5f9c9070fa92fc647980dd14ba30e25f2c85b14412f7645e8ae2944f274c5134bcb8f2e1d8c2f8805280d30bac1e8890700d223c25dfc71110752db622d876a8547291c1514aab97b22aaa5aeca8f160d267e5438b57133e28845474a278e22289a593c71110b52c3e45d88bc960f1bb44cf48cd915e23322b2c3110ac923de37e8ba511ed2b5e0ff866a86031e641a6830102260f8419f461982a205ea2f7c6190bdd24862e18863150e2c744908608854b0f3c1524ac18bb6038a489c79710d6072214ac21704320a52272c41709ca113a46ac98b0f1a20b4145891285470a8c46a4abf93a621645df411182222dc2555c8af16492a1642c8a8494df221438889fd13a6289e4ed8a2190b22d0a50fc9bf11a5281e5818b0505a62c743688b40908719c442149f5915a2bbc57b49f38f2208ac11f8b0693c707540ba46a3951e1a8a0c5c6f70316289a441c86311061f524efc73313f5273654888ba939704bc3c746958e461eaa041c083149d0a36148828c87ab0f541da8a5e8d130c5c34a850c8bdf17bc344407d80fa05e24e4c1310f15155e221855701c526ee5c9872b1729027e577809e92232444457879092f7209c4b186ee8feb0f44423897a865b08441f482f10fe90c0e3cb84490606041c19649b9910a2d5452e482d931620b24d3c1e514b9267e592877d12c71f2455243d987c62d720a4c087052205220c5c08107b2062c0ba46818f261a045e549618f32248e17f8391045630aa489c711142e1702481c79104da0ba4133480b989a295c05447df8f1a04bc51080451015093e0c8824e83931e5c17f81c887a30f444d389a90fbe037246ec863028e2972469c85b10b22d0a088c83d02222c3245bc90714760a2a452c97905d5228e4bc85c2841b0c4c1068a0e86831e641c883408e431ccc39048818f360a3c440489b8f261d8c46541d78f1a075c53746b987be0844469458d8d7216142c6449d851e220214ac49d0b96229213dc295110109e6601878a84eb09d413d885e84eb09d413c46cd8d9a275a443c62f0fad22061f08bf090e70a6414d8a4f02d217843c7438d8ba20e3217ac0dd14b9077617a81dc90e31e6c0d380a90a1a0a6c0b4483b93a621644ed85f8835b12cc56b4043808606b43c6898b13fa1e2c4bc88850a0628ac1d642eb85d6269c4d487df16a906b652281ac905b))) (q (q (ReplayFast.packedGroup 6 0x8b45b383b113a6276c42c829b05322c64343817b1536262c3c6878b12f2306c44280dd14ba2b445ec832709ce2afc4fe8a4f029a241c51d87e2829b141c0a68bcc89cf2bbc37e8ab9174a2a4462a88ef15c62b7457b8b8118ca2c442d3885d14e226dc5ce44a58f2a1294273484995361e445058b57185606145a146878f2e08b4040c8790101184e42c85f88be71adc227447f98a2235a0a3caef15c62bdc52d828705a60b3c46b814718a10bd63c58979110a0bd2202cc5515c5052657788ef0dfa24c2088c47f08f902ae0ea889281031e340bd87950cf602043a981490f0e1ba405587f70d6e154c47885bd137e028c3fa89ff03661f5c50589a915b220fc4e389d313b621645a18327115a245c3c886f3174a2c6454d898b0f1625e44eb80dd157e3154571828315ba1964088814915b223c42de89bf01461fd43eb89ff1416271c4e989db10b22d0c193817b015622b454d87870f2202043c5878d0f2a19ec3a986e90fee1adc2a9898b12f2037455f8c5515c60a0c0d989a9107e245c3c781d1080a2a1c2f9814915b22a6c4df88f10fea271c4e989db13fe21645a1898b12f2037455f8c5515c6236458e8023187e224c3cc45f38be61d2c3a48be10c2618843c5878d16f625a4424811b0a9517ce58c8add0cb222b45d28b7f184d0446483844314762f8441c84990e6a314454388d914b604443a587490c26262c3c68b7b16fe144c5e0891111b504464568a5b10b2274c4df898b184e04446368b7d16ce29a41f487e70be6008c61f8bea8c27119c34340ab82922b6447885bd137e028c3fa87d713fe282c4e389d313b621645a18327036626a441f8aef0dfa2a6c5ec8795174a05ec3c386e916321e444c5878d0f1625e444280dd157e2a4462a8ae311de2bdc56e8659134a1e443ca878702f61e343c7814901021e2c49580ab0dd2122426681d10f322fd42c48612934b241c1be8a3b1072314454388d7050e31b4337caef15361e444708bd30cdd02ae05580ad011207443c38b610dd21d4c2a5874b0e92046c4d2868103fe1e6443a8ac30f0a0c6a4d2c08903a21e6443a8ac3000225a44d2492b8f1e07440d48135026e1714044892b07c61c8c0ba8799029a297a495c7870f1a02040d48a510f16307c2db817b0f2a1ba424c84cd145e1e64309ca9b11e216f44df80a30fea1f5c4ff8a0b138e274c4ed885916862f644c5897901ba1e343c58885157e2a4462a88ef02922b6419381b3135220fc57786fd16322b8c57b8ba507d221845fa8b4518d6235c1438b7f0c25236e5348a0c91a704d4604484d927e16222f9c78d05fe0dfc39d8b770ae5162e00180f089d304d4182446d8512008c61f87cf11250206040879887b30a6c52740818f2e200c17f817b0f0e1e54374867b11e216f44df80a30fea27fc0d987d7141626a40a48ad9107e1e3c54d8791138e262c3c6878b12f2221406e88d3064e110c24c86f9174a2afc5488aa50fe62b8c1f487e706fe1cd44008b770e7604dc09a808118d60f645bf8b6911b21fc45898aef115a162a219c79d0be50cc65b888ab18ca18d42a18a330b7502063c68443004630fc5238b4510be0ffc0408a40829305243cc42d58ee61ddc3d34149859623c42de89bf01461fd44ff81b30fae282c4d4878f02f62a6c3c889c713161e343c38b5b126611b4483844314760a2c42c83e906621e5433d86e90df2126439a8ba50f1625e444288d3127a2f643d28c5505ae245c4e987e718a22b941418b1910722a1c0a48add0cb20b2c4ff89bf06fe2d9c62f8a5b11b630fc627890f086505264008a4f029206845fa8b4511b6296c5bf82d486630fa43cb83cf06fe0bfc0fe83310f2a19ec3748735125620041ba814903420cdc4b9446d92661e3c2678a4f07d202240a5c78f03a2052a219cb7f126110163a987950dd21bcc339861b08661ccc2fb8b150bde2134617846d183e25a4202417b82f62ab43c940db892e176c06d417b82f61dec3ca40ff87820c4407f40db88f213a406d4c6d96e622ac5064c2794b604445e08b6712962462480cb73115504465b888ab18ca0444480496d95c63182472cabf16390eee41c8a8685ab2b7432c861305aa317a0bdcadb11e216f44df80a30fea27fc0d987d7141626a441f83bb0f262a6c4e3898b0f1a1e1c3c58979110a03744698327163223943c9817b0f3123964838a3b127a315457189d310b2314446c87f10596245c56e86590f260b2c52d8ba515b625b43cc88e50f2525b657788d711c22dcc4558c2683d70a14222896d03d505ee044878f03a2133c4998875149e2b0c0d4414b935a06a456187c5022e052c0bd48e596b60b2c5d28b7f11c931ae54d87910f0e2c7441c8a8691cb2b7432c8a5b1782184c49688030c6a2d9c2a1811111c931a61828ae098cf05f45204be594422f9450b8606941b28343cc4c5195361e44628860897431e343c88ba098cb2dfc4964c638c16317e5b888ab184f1e645bf8b5b125a2e1c31a8b9f18bd28365bf8a0c86fb1e1c22184990df20df24a5c8030f310eee1dd894b0f2d0eee3c587970f260eec3cc878d174a2c643cb88850f262b6c47885bd137e028c3fa89ff03661f5c50589a9107e2da454d89c71316200c4bc80dd11a60c9c55f8c5515c62dfc630437d8f0e0df46134bb594b60a1c1698bb511ad24ae3cb837f05fe) (ReplayFast.packedGroup 6 0x9f43cb8b6910060e744d4883f122a2c6455c8929174a18d42a185bb11f62e745c08add13120624193439d8f3209f4491879684fb23c42de834b0fea18bc4838787147623540cc861513fe282c308898b02f61e4c1658adb01322bbc5bf879b174a2c6413e879b16322e9447885bd06961fd431789070f0e28ec46a81990c2a27fc5058611131605ec3c982cb15b602645778b7f13a6062415d8321107e252c48a83310fa62cea13ec39d05760c8441f894b0f1625e448a8331110a09f421a8b3a8fa71e1c51d890711e21e2c4bc838d110a2a1c3ea8a8f05ad10d654882d687771e1c5c98b95136e28bc396881c8313274c4ed8a2716860e7461689b303110e764df87871476241c4788be486971e3c3cc83bb0f361e1c51d88f1120e2bec4ff878f0f260b2c56d809915de1e642de8887075a282c5d2883516ce2c643c58979110a123421a879b0f320e4c3c783e9023204bc2ef839d0f161e5441a8b67039e1e1c4838afb01322dfc0a285d10a3e22143c982cb15de2b6c4ff88f10b7a0eb44438a0b135220fc48a879b0f0e1e4441c8a8715362c645d28a3b120e2d644bc8555091a10b45138321151e252c552834a886b289c4df832105762afc4a5883f15220b5c56e89151676318a1ddc8350f2d0e763c781cf0f0a25cc4c041458f0e12643448799072604641f4839d04561e2c5ac85d10a3e2b9c335855503fe10d421682e51752253c0a28a7686432aac1dd8b5c8207073c3cc811907d20e4c1bf82ff06420dd408187d30f0925f63bd8794813302643cd877b0f2920ce3c7812f0bbe20ca463c8c70c120eee1dd8a9c86972bbc198893106962cea3f9c7911536316a16bc78705a21fcc41c82d6906b0e4c09782ff0a19207621688348b7f2cfc0a389b715223154477814706622e4c5ca8a5b143226c2094ca07013d02663c7878d0f320e4c09783e90232073c3ef881d0a0a05c45e28099010e16fc094440d881a1932486c09f06632b7432c83308eab1e6c3aa88f50f590cc6198885b1219252e57782cb1311170e4788787120e28ec2e1439794361e6a0eec39703b924ae408858889fb1e3c46981a916a20db20f2cb5d164a287c0118c4303c909ce275827309f9064e0118192923308440234913987e2f5a486cadd0cb22f0448c48dd8b82276a11ac5d10a3e1dba119c3e9046a08cc08b8b1691b72e4c5dc833317890e763cc8211073a0cf23afc1cf170914263c985090ebd0b161ef808505891d7e3af869c916f158456e48ab84ee112a244c489092e26021c6c38d0f15216e4a58b668fb72364618456185960a0a273c2cb122d0f3e03b8b4a873315ec2b043038f1e2b0c4be429f80d608b43cb406b8f0e01ac273879901e61e5a148c85913a626fc4788787120e28742e18ae90fb503ce3ca88790dd219ec3c7873501e501ae3cc87870732139c3c987950f2e0bfc1c9837f079e0dd41818237052201ac14f890489931e1c24b85cb09911f6e4df845b0fe6008c62187da836f06dc3c7410f839e043a419c78f158627922c8c5910a11064e61f81930889041e08388c286071e5c1bf893306060e4c17f823106e903ce09780f2828f2a4462a814690230fa449f480987d2073c08c818115751ffe3cb837f12251f6e0f28abe8733139c1cc87970f221e6c3ff87948c0f26fc4bc86070fb50b7e0de82de8fff1dec4e587fe87331e441cc8a4509cd0e663c884e70f2e0e643c747db90b22d0a3dccaf7187e2eb2343c9bf10b6184a1ccc22b07320c1c4a9466f814618522a9c7b915b907ee1bf822b03f609ac12a44e78f2e02044758798894b09d4602442f910a216c56889d314b90f6629f89c903510df623c883085eb0f6456f42d7950e22ea167c8330f3507b64df8b1d004630fc5a2819503d90a764c582f50f1907b6550860880fb074400f8021142a1f6c03e417b91e222dc3c3414d937e0b4c167818511b905264578826828f0b5c0a4408191e216f44df80a30fea05344ff81b30fae282c4d480810f3605ec54d8791138e262c3c6878703da051c456829d120e28ec4e9885913b610bc5a1886317b21e945488aa50fe60b5c3ca86e90ce21e6418883e114f620241d88ad916ce0f4c57186b70fee0a0c2a98b7f16322adc56e8ba5150e2e044bc860911b22c4214ec14d01021e6c3c783e30f3202a40d3829b0297293c0a541478f0e05ec040814d18262d9c57788f10b7a26fc05187f513fe06cc3eb8a0b13521e3c3cd8a9b0f22271c4c5878d13a621641f189db168620445ec87a515b20c9c37e879516321ba455c878b12f2221406e8abf18aa2a444778add174a2a043cc829905360c44527829d0c362a1c0a5890706fa28ec304814711ae2dc433788ab1419052e044814a853b0a7448641ed810208b43cb415183da16920a6c17b029a1a1c040879b0f221e343c3879907c229ec18884d307620f4c3c58c1b0b9614fc3ca84a50dd208dc2c78c1903e62ca20a6c79916fe02043cd831107be122c1478ad905360a643c3879116321e54343817b153626fc47887f5138e16f405187d70c2a262c3c689d31076216411689f113b618444d483b116ce20fc0a681170f1625e460d8173110a03740a88a5d0f8a2b445278bd9064e27f455f84e6829b02043cd831107be122c1478ad911e216f44df80a30fea1f5c30a89c7107618444d4883f0f0e)) (q (ReplayFast.packedGroup 6 0xe437a87770ee62c644918b67174a274c5bf838d028a262c3ea87d315c60b2c1f48561171a0cc45c98b95136e13cc3ed872d13222ef4045847913da29040c08588869726fc55f8a9105ae2b8c6308b93172a13cc1ae899108f228bc055c003015625320a2c79b0f1e1e643ca8923039e04bc0a242278f261e3c115839111a61e343ef8951039e0464097838b0626010428288011302015c1c18a3512e61c2407383e506720ccc42f81f983f2089a196c97f0a250a8e4bf8513130610820f1ca4f03c509f638a897f0ede0fb2132c7db066109362678933006108f612688ca83af18844ba41478f1a04640eb412997262e544db88db0e5a162a079c10f10122d1204fc42912a902662be85810d99011e5c98b95136e0a8a01cc79b007225bc3ca40398f3200e4023879b10f201ac04481d110ea0fa404c822f15860e7204cc79900721e5c3c3827d008e1e6c3ca867b00d62d1c17f837f03a20dd425381c880731e640238089013209f404f87950f361e1c0a3804703a21e641f482f1045604a447885bd01321e6440688870f16248c5b3822b008e0bc40e883e913a609f404f8b190f2a2e9456c8aef16fe1e6c3c3887901e627fc4df83ad141624ec42c886117ea271c14e86f713b6193c431826905762a4401c883f160e280c5dc8994828f1e441a580f30f1504a644c8bf504c903ce2e8875908e2147c0a4876f0a0d011e04f8ad904fa02645778b7f0f321e6c47885bd0f0e241c51d8129137e0a7c0518ba5163203cc3cc892316ce1e1c3ca827d0f362e9447885bd025226fc33780a3053e28ec483809f15b202645778b7f0f1625e44428a1d0b821f5c343861113a621642e1842f06420aec41f881d0dfa2a745ec8047072e27fa079c7911536020443c883901e627fc5438b670fae282c0d9860716ae2a3c3c589790baa0c843d28885143a0a4437e8abf0b7d04a63c38a3b120e027c56c827d01322dfc3cc879b11e216f4094879716d2200c5d289230f222a6c58c8879107203cc4ff8a8713161fd446a817b0c5e066430a8a0b11f21e2c4bc89a916ae22144e98189107e1f540a341298f3609f43ac878708e228ec483809f15b202645778b7f0f3223c42de823d0f222a6c5d2878b12f220341c688850ba2147c50e85c10c5e2a1c0cc861511f21e5458c8879029227fc4e98bbf0ede289c4d48b570ebe0c84547883f13161bf43c38a3b120e2bbc47885e50faa198457188ef15ee0cc40948a5a829317745b08148852f147c3c389c10d061744221875908e21ba424c85dd16c2132c20b85f114c210044cc854d12d213da11ec795013e2b643c380990f3209f44b0838d150e23c42de880d0c5e185444388f912f228743c58885177e175441f84710ba21e6c28f8ba516ce274c45787591476241c5bf86e9093217743bd8955099a17c44ff84290776289c4bf8a8f0d9e1dbc376875f13161f5445d845b11de182c49486350a8616ec47d8b9d17022c6456e41498be225fa081c78b0a3e263c5f48a31146d027e3cd809f10f21e3a04fc09f0f32040c49d8148806308ac1c882f1149e234c1b88ac3089200fc018823d04d1052619680808207027c3cc89330f360fa404481d110ea21e4561839c813f1e543cc809f0f2e0bfc1bf88030f3601ac5b487871476241c13e809916fe23c433d86e90e6a274c4b08ba506ea1e4454d839313161fd446a8b3118ba1e2c4bc88850ef620ec2d185e513fe18444d48bd911061fcc58c8146813f05243ca86bf04fa1e6c3a9879901321e1c33d86e909321cd43c584cd02061afc3cc88f10b7a26fc05180990fae1e1c51d890712f217043c58885143a1a1c5d282cb1246027a081c79101020d2c22186f9072604bc081808b0bf62d6427185690ada01645518a930c0621ea0a4c7950f361dec3c7409f96ce23c42de80a301321f5c33786110f0e25e450e878b1476241c2e0879b10b210bc15d89d30b8609f45778b7f103a2a745ec8149122a011c14b89fe808f2c645b3827d0f0e126437484cd013222143cd867b0e6a2dfc55f80471522274417988ef0dc20cc4498809f17262e544db8bbd0e5a11dc5fc880e903b2c643c384990dd21334442879b10f2110c41c890513fe2a1c31d87730eee2afc54782d70dda25ec5fd8a2f09e615fc139c42d08b1011e3cc8391042202645bf87871822011c1028267032a218c54889d111de24c4517842d04e51afe3cd881d0f361afc3bd87948d7f1e544ff8ba50f32026413e83e913a61e1c238879b0ea628ec48382cb15de2dfc47885bd0dd212643c58979101a0e3444285d10a3e25545538a1d110e0eb4543842909e2289c5058a8f0baa1bb44bd89150d7e0b2c5778799013209f447885bd101a221c505878b110a1e1c4bc8a1d144e0e345438a8f0dda0eb42ea897b122a17443748499099a0eec3cd8ba513a62dfc4918b6716322ae449486350a8616ec47d8b9d17022b7447787d3131604bc0e781448d7f1e4454d84430df22a9458c89050c4225fc3b787e700e21d7c5a2898b08b61f5435f481d92de1e5235fc8ef163a243221ac833010109f63cd879304fa1e64499897d02970fa43c784cf02950e760ba814f0b8909f63cd827d0ef61e521a5c6bf010109f63c38a3b120e1e4c1658adb01322bbc5bf879911e216f44ff834b13161fd446a817b0c5e066430a8a0b0c22) (ReplayFast.packedGroup 6 0x17c444d40058f3600143bd879480e31e4c3c58c1b0b9614fc1cc843280b3278c09f4039953601c43c840058f32001402c803900fb02043c7812f072614341898434807300143c587990f1e1e1c01c879b0f2201643ca807d0ba21a1437984710dd2039c078879705fe0dfc5a381d10392129c39a837481e31e6c3ac84710ba21e3c28f80f301561dbc08085d10f1e147c0e8879b0eb202ac29b806b11ea1d541f786b3023615bc07884f682031d5413f878c81e71d1c2d0859f12fe03c62f882d881cf1e543c384a305d9020e041839c8157119413b876f131901f63cc80590f2624cc0a5406b8f1e0744098853d07b205744d687c5029e2b0c5628001011622aa02cc78b11e216f4483878714762bec3178615007200143c88a9b0f3627fc3c78b7f0f320164456867300fa1e5c5b4806b10060fcc543895f174a20d41bf82ff12f21e344c588d5143a221462e883b0312274c2f287d513522d5c3f98a8f0cc21b1c3ca8b1917c22d1c5c6823703922b941ba834d066e204460e407d80b21e1c3cc879b007219cc03e878d000a0204238851f0ba2124c3c884430ea61e545f0849916c218845bd88f512d21c544bf87b307d21ac43b7811b1866280203ec9ff11e2241c3c38a3b15f616f402c88871416001454d885913a61e643cd80390ce61e3c4bc85c113b62d0c5ec83ad13521fcc5d288ad0f221bec5bf81cf023220d4097839309121edc5b386890a1a04a43ca8b1910722f8454386210c462a3c03e8291137e1b1c4518b8d10c62b940798b1c80fb1e6c3a985d10a3e11c413e40718b26314202cc78f11e216f4483878714762bec3178615000a2a6c4ff8b7f0f321e4c56d80590f2e2da44018979143a17040cc8a0b0c2226a441f8ba5106a1e344c588850312274c19387d518aa2b8c58c8c6080b32b6c3c9878f11e2241c3c38a3b15f600e400287910df62a6c3cd89ff16fe1e642de8ba500b21e344c5808111aa22142218c5d02f6274c1d6883b144e26a43f9832709ce01f45b382df0f2a2c6441c8499150e25e43e987d515c6158419887db163a313c62180f1044a2d040388bf505920fa406b81d303d501f63c38a3b120e23c402c88d515f600e400287910f1a262c62e883b13fe16f41d689a902f6221451387f30f262b6c19384e71536274c2218081174a1bec3cd8b7f0f321e5458c88390ee61ddc24c8a87151e2a941f487e700fa07545fa89790fa62d143ea8ae3163a1584132407d8f0e12642218adb0f262e3c1cf84f109e601c44908c6080b32e9456d87930f1e23c42de89070f0e28ec57d862f0c2a00e400287910df62a6c3cd89ff16fe1e640e78119106a04bc1c98a3509121edc5b3850d12f228742e08b19107206645438a0b12be17545ab883f00b2053c3e340598c0e07945478129052225b2002c799000a248c3cb40418f2611c429785590f3d00963c781d10f160e4409884fc800b1e6c3c7879904561e2c0028147110a00e429c81d113fe23c42de897907a2221c50583ad12462d9c1c88ba516fe1e1c27e812f1316037451382bb0f2a2c6401288ad0ea61ba402089bf157e2a44376897b00b201f43cc878f049a001203ecad90fee2c1c2c48b8d15c62c3c1688a8714262fe42f7887c80b3006403e40418f2a1e1c01286e90f361d4c3bb87730f3200143c781d1072208ac27e89c9028e00e429c878b08e2147c2e8889d00821e3c3cc824d0009010635b858f0fee177452689d7152617c435a81010e6225fc28485af138100963c78799000a09343c9400593fe23c42de879b0f3225e41e8888714160eb43c38a3b120e2874312800503120aec3c588850f2a089c3748039115a126437a86851632248c5b38ba516fe01044df8abf15220b5c376897b0d8e016458c879912462d9c01c822713fe23c42de879b12f20f444438a0b0f0e28ec4838a1d0c4a00140c4878b110a01044df8abf15221bb41d682bb12f60b5c36388590f2a126437484cd0dea2e944e988af16fe02ac3cd878f0f3208ac3ca839111a600e44a881cf023204bc61b81b713020c4c0de83e9021e30345c4818b12e60ae4224802504d102ae4c5805715ca31845178589129a07545fa405995b22b8c5c68b93172a28241ae80aa80af1e1c51d88f1118d01064ff88f10b7a1e6c3cc897907a2221c50583ad0f0e28ec4838a1d0c4a00140c482bb0f162214113879509321ba426680390b6222b437a87770ee61a1458c892316ce2e944e98b7f08e20e342e88493099605141768a87077613b4277898b11ea2a3c3ea87d30dda25ec3638b8d15ca2ef431082a316f50016113879b0f1e1e64115878b0f0e1e5424c86e9099a1d4c01c88ad12f223c450e89ff0b7a0f444438a0b075a0e444698923174a2dfc3c687df00b225440e78119025e2a8c1c58313008214144008b590776260402b8973070628d438483e506720ccc0738b9b05761e1c3ca84990dd2133458c8b670f3605e40a78181000a07e44df859706322b6455f8a87064220fc5488b0f1715089e3c3879b13fe23c42de879912f20f444438a0b15b628ec4838a1d0c4a089c0c483210f260eb415d883f0f1622143ca849900721bd43bb87731632248c5b38ba516fe0d2c3c3879b13fe23c42de879912f20f444438a0b15b628ec4838a1d0c4a089c0c483210f260eb415d883f09ce1e2c44287950932))))) (q (q (q (ReplayFast.packedGroup 6 0x21644e98b4311da2bbc52d8287029a302a07acadd131218b40a6826881cf039c3c940f197ce270a06aca9b0f222ecc12640cf8d821e3204fc9cd17b902160a48b2f029d009604282250049023e54d8404810b2b643c98a5b14a6009654d8bb50f2100163cc8005093a0092040cb9911ed01c63c5879706ea263c5f480f480af08dc2d840258f3200943cb800507c2015c0474025804a1e1c038878f092e015c3c98799000a0c441f08081072208ac29a8a45070a1e3461485db09720ec43ab83d3010a1adc30b881700922fba042c8f10f0e009451d890715f616f403889fd075a18bc3eb8a0b0f3200140408979091a1e4c3c78311148a1e343c58885144e0aec2648535070a30a442e8ad9115e262c4e987d503122c944ae88eb16ce015c5bf8aef13121e5458c8add0c1624dc5c08a2f125a06dc0de8b0c8103015c3cc8005062202143c387930f2a1ba4038878f00ae1e6400283110f16172c29484b91016069c5ea829b0e6a03c44278080810b1e341c9887080e3015c3cc800507c201c43c387930f2a1ba400287990622015c25c87570e6a02141c88bed11a61ca2042c787004a1e4c00287990622015c25c8757019e1e54374873512ca0f841d883d30f220204238808509321e640d3829b125e293c4d18bcf00562b3a042c0250f0e00143c987990622015c25c875707c20ec41e987950dd21cd44b2808108e2105c3c585d10932132c53084cd07761e4437c8ad911e216f451d890715f618bc3eb8979091a033c4428bbf13a6262c2d183270c2a184415d8b1916fe2bbc0d3829b03ba052c5278c2316ce2edc4008389071e07ac6148383131200ac06a82cc80e3023c3cb405784fa1e2c3c380250f2a12643c986e9099a0014626873515b2021442c890711e228ec4e9897911ba26fc4518ad10b7a2bec31787d70bf20c8458c86150c220aec14f87530f320c445bf80cf03f222144c58081115e0e441c08b4f131e2d9c0fd88ad0b621adc038806b12ba1d143b981f113ae2eb44ff8ab904be13ac21c85b7085a116425a828300ae2a742e78627013e2b7446c8a8712522e0452d8a69036e26d446f827683f71e64002831107221e1c62687950dd21cd43c5837506f60e0c4c78bed11a62d3c1c081f9019e126426683e11672229c10882730e46046c10587530f16313407f86410e9210f40fd420b8416240c0ea817d057e05d43a4886f010e2ccc378427d90f21e3a13bc15f11ee150a038c08510b2009448388f112f21e2c44289bf13a61e1c51d860f11ba228c5688793053e1d4c62689cd03b22a1c03889fe810b1e541bb878b0f0e1e4c0028c4d0eb211c43ca86e9082e12642e884cb14c2146c39a87990622033c0fc82770f2607e400287990622033c3c38c4d0eb211c43ca86e9082e12643c585d1099629840428735007e25fc14b879107220e044c7852e84ef1e5c1bf8b770a5e07cc4918791088610243a589c0816302c407f42738736074c1ee426d91d21c8a134c9cd17ba2bda132c79111b22ef4163898b0fa9097e3c584430c7618fc34789d703e213ac139424d96da2f9c0a2413182622f9c09f423d975a2f9c5ee423385960522113c8d91679082e002879906221e2c1c083910ea600943c383df0422229c391807d05e625343a481fb83e20b9458541f98f0e001462687950dd21cd43cc83110726254a0f8c78b13ae309422741eb95ba1964494817b03d6150a0f7cb270c2507ae5c081b7077d079614c81ee83bb0c4440580a9034e310417a410382061e5a0ecc59d127a2a442a341cf88e62dcc39e41cd973e2aba0e4cb9d0c0106f65ce853a836f2e74557419996e62e1a0c5cb7111cd062654886ec82f72e942d34179974a18d20afcba511f9057641386fc829f1bbc37e414b907e1bf20a4c6ef122d051e3888198828b22f43b5413f917a2b92098c45b15c904a612f8786823307ec263410f879208f2080c2330f3103fe5f0879481d3004418d40c78c2226a2056ca0b036626a2012c0050f3203fc01240ab83b2077a04fc7930f2a1d4c5ca887713761c343bb87c2810b027c3c34083889203a4114407d8f322b244b8406b8f16172c2db8c190b1d010604282c50d7a152201fc7930ec619e448d4025800a1e641f0803f0f1e074401280890a0e24ec43a8311006202043c7808903a20e740ac80ad17c500c635c820b00610096012829f000a00fc3c781d10f320f843c9878706221e2c26980cf008200fc3c780050f320c44067879309a600943c583e1142a1ef414f87870ea601f435b822b07220e043ca88d3131e1ba43fb89d7096a14742c780030b6e1134068820716ea0a640f888c8808300ac1d88c1f07b227943ca83d30b6e0204374858f07022a4a012c005007e1e3c0e8879907c21e4c3c383110f16134c3b280cf0ba2020c3cb87950dd226842f88101004a2d8428f85d10f2611c43c781490ede01ac05580c6804b1e441158381004a0102080c02b0762057c2e240838f1e0c440e883e1135e13a414c83031586020a079c5d10dd2010201fc0050f320f840448311007e001462c878d0f0e17243cc831101120f843c98c490eca1e5443c86e9188e0b3c546879702b203cc5628a3f10ae1e2a01fc93b01020bc4115839111d20dd443c872906f62a340ee803f039a09b413440f38f1603c63c3879308e21a6414a835081cf) (q (ReplayFast.packedGroup 6 0x2b7c11782be8413026434e40b7821e0a7c3c6879108860f744a3837f0f2a1be454d8885033a1e4c33d875915b227fc01d8b1913161e645bf82ff12f2140c4238c5d141626a405b83950e7608dc07f88f301ba289c1938209042e167c28a82810582088c62180df10ba2b744ae84a1063607742b787070bea1d5452d811b0ac61dcc1f7833b0686084c1a6834f064a19443b687210836197c543885113860b8c5d684c315ee17343b48aee85030a7c3c689d70af2046c2918301089d082656c89ff053e262c3c6879108861e5437c83dd033a1e6417f83f312f2140c4238c5d141622143c9867b06fe1d6408780b70e7608dc07f88f301ba289c193822f026a21a44468785072a00ec4d48b7f05da275c2bc811b15360a7c4c589790a06211c62e8a0b0f1a221447980dd144e2f6456c8327033a00ec4d4879905fe2dfc4e987930eb22c643ca83e9010e0824563833b07ca1e641f482ff092205cc0b883470692074c0cd892705010f9612e890708d61f545438bb3010a009457782b5119d0bb614f819d0f2a1e4c33d879101fe2a6c3c6875915b22c641608223188621744ae80df15ba196418d81dd05da17d452d8a8713862eb457b8aef0f3a25d42d2869708960b8c03a8a05037604a206fc7930582088c42e8c4315b226241418aef175a037c584430180061e6440884f4850301d423a804b012213d205bc7910df21e34221857306ae275c3e886d50db602dc20a8648821f0a7c3c6879108860f743ca86f9033a0c1c087845f07e604dc09a83e30e4626ba087c799021e11541f2813707c20c1c39189ae821f1e4c1ee879910060a7c3c687910886251c4e987950df222140ce867b0eb22b644ff803b1632262c5bd80ff11e61fd462e8a0b13522dfc2028225043e115c11c846f059221742da8a8707ca25e41a582c516862124047895d05062b7432c8929021e0e541f68bc1036e057c2a188f7173226d45b480e7037628b2087c23908ae087c11283e1060e0dfc3c6879108861e4c4f5888f0c96121c08d85270426179c1e2833b060221ac1b48281006a19b4362810e880b0a7c3c6879108860f743ca8b7b166a0e54183850d06fe1cec1178231149e04d40338b6a809b0f1419d886b06d201321f9c50d15be0e5411b835687db2b640478a9b0f22296c46c8b1d187e291c08984f487cb0c1c56f822f057d0f761ee845314a21e6417f8c6887bb0a7c3c68a5112d2000415f879887b317d420e882b00a50f465bd867b071a10dc3228705153d0f26286811b12ae293a073c6f90886273c16c881901ce27e21ddca9b13862b6419387910f262bbc0a7832102962e4c5ca8add0cb228640ee83b79362073a176cb7b0886147c3c9867b0eb21ccc21f866908560bb447a8c02875b2a6c5ab8ad90f260c9c4e182d684a71e4c3ac8589177211bc35d8b79006a09c455e8252873b147c3c987590cfa277a1cdc28312ba0a521ccc901033224b40e6815f0a86082c47b419d8f3606741e08840872f1e2c4bc89b886631dbc4f1419d8f16067411587990f360c443a08391034e0a6c611419d8f361e641f083110f261e5462387410f220e5c28f83310b8e0a7c3c6853f0ec6222c0d3829b149e14341ca839b13460e6425985db08861be42f083850aae20a461e85f50fa2067405d439b8a96046c2f043998f221e340d689a30bc208dc41481a310010e5e1168796870f0b9c1c383b6871b1e342bf851887170eac4eb43778fd202540b842a393a60a8c51042df85361ea2113c2d90dba2eea06fc2df0f25016e06f805a808f011c113435d95de2b643c989890c5a1ee445f43318f360cc4188879880b700d4138805a858b27fc0b282c484b309641a04297852e1f52079c7930ce203ca1a5c9d306950d460e68b7f13690d2e14b82a2867300dc08743378dee208a198c29f0f361cfc14d8299149e1e3401581bb0355079611781e4865b10c431b42d785ae313c0ae432195b22d744e18ad90f2626243168afd10b906f65aa81bc85db0bb43c542c38fea262c3c6828b0585048e091859486371e5c5b4880305210b0e46e8a1705850b6637c8bda85a727fc16c4233939a027c11982d286330cb422543058f320e443a741e78722079a181c211068104063cc810110a50bd623d896885db10c460042df8dca210a131c3910422098a16cc2a316850b5e0428aef02ba0a4461f855285a722dc14842d19536270a164c75908de117c23542c7905a259a0aecaef16da05741488add129618b456c8bae858b303c5f942bf860a2a52151c82d13161e343c58979110a2d54161429f82662caa14bcc0f120d0a5656e82919572072212fcab904bd09fe14189f50fe109f61198ab9175a22dc0e44277949e06aa0e4cb8110e6072207acb5d02962ae449481790a8616ec0db80f5170109a63c987530f16119c340870f082e1c4c58d414d8046310c0a689a6839306dc0e48c3484bf2b7432381dc804b2b640478af70fe22b74250802503bb2f0449681790a8616ec0db81cd10b626d20a7ca9b16ae270c193814f157224a40bc85430b7606dc5c081dd15b9009656c808f15ee0092105cb9910b6237a0fdcb81036d07e65e8863083d70a1c0c2847e83bb26243168b03160a0b4c57b86d11241073e5238646837b2c9c5104195839e2e620a6c023187e0652012cad90049052654e8aef150e) (ReplayFast.packedGroup 6 0x241c1518bd915b20c9c0d08b7f0f3200ec4d4878d16320fa44ab833b14fe293c12e808703ca0ad446741e58f262a6c4e9897903a2241c44287d51766213416b41718f2a0a7c3c6898b163206744ff80250f2619ec3c880ff11e61fd401d8c5d141626a40268b7f0222110c0ea8b35072a1e642868313062a2a520b0c6b113f22f3a088cc5d14161e5c5b38791110a1e4c2a0853d12d20e744ba8a8712f2037451380b7875a01564db83ba809b1e443c9804d0f3204443c9819d0f2a1e4437c829f0f1a110c3ac81d503a2089a026c19d004a1e5c3c987950f221be43a4829f0f1a1d6428f83d908861e64188804d016e0a7c0ce87950f261e443cc83110f1a1d6437c87970a3e1d241ec89d70d1a0e54286844303aa15e408d8054816f02dc3f441118fd204d41f0831108de1e5437c819d0cf60a7c3c681bb021e28b42e2822f053212dc4ec815901d205d434d808b07ed02de14f878d033a1d643c884430f2a1be43cb87490f9a147c1ec89d70f320c441f080b7026a04dc1ca83110f2e147c0ce80df03e601c43358aa903fe03a443440df845e1e140338b6a816f1e5c3c8864b090e04f4109833f178a0cec437882506ca0da45c1805280ab04d409b879907c20c444ab8be302c22daa026c7990f2e067414f878d14a214f44b4850d0fd22f2c4ba839513ba07540e887e10806113c3a6811105f100964e987950f220a7c3c68885033a1e4c33d8ad913fe00ec58c898b07ba01340ea805508a61684287845f12b2136426a8aef120e247c4168c5d141626a405b861b150e00943f48a4f03ca1e62012c79916fe200c4bc82a3064e0eb40a58b69004a1f5447986e904d102de4ff898b105a31745778795095a114c4e987910df21e3444287930cf62b6458c80ff0dc223cc37282c305162a1c4248a27029602dc4bc87d516fe009202ac29f0f1a01340ea89d30f2a1e4437c8885033a1e4c33d875915b227fc01d8b1913160154112821f047211bc42e85b501be186c310862316f62a1c4bf84550a2a1e645bf89790a06211c62e834b14162d0c42489a912ba05c46078461096e0e844e088f3058a009457786d50f3d037e02a8239043e16d43c9822510ba01341ee89d30f2a1e4437c829f0f1a110c54d8885033a19ec56c89ff00762c644c580ff11e61fd462e8a0b1352037c10482170b3e1e645bf897906960b145a1808f17660c9c5ec8283010a2b7418d84a103ba15bc3aa8a5b0ad62bdc24386ad15dd082606f819d007627fc14f898b0f2a1e4c33d879101fe23cc3fa8c5d141626a402a8239043e16d4112885d08de115c3c6804d03aa0f741bf89d3110a1d6456c8b1905922a1c3f4897906960b145a18849011e25741418add09421e645bf802506360774577897507da1aec22583690672281205bc3070fd2293c33f80b681bf01340ea87e9026e04d406f417183ca043e4348a4881bf0c1c1f18723135d015602681d507ba0dfc3ca87910df20a7c3c68443153606743c9875915b227fc01d8b190f322dfc17f87e9026a25e402a8503046e186c5bd88470e762a1c62e834b1092282c4d480df026a04dc3cc81e516d6019c52740df821e0b0411187d110ba257406f87930bea1b6a06fc31b15ba288406f410f8f220a7c3c6873b0f2a1be44eb8209019e0fbc1fe8aea80ab01340ea829f0fd204d41bf87910f1a015439d822f10d2292202aca9b13fe0a7c4c5819d0f2a1e4c33d879101fe23cc3fa8c5d14161e34442804d03aa0f743f4897901ba289c5ec8ad9064e015401d89a916fe17644e986f908862c643258487081e275c067813d021e148c1fe8655089e198c5758a870cce1dcc4e18769010a0b140b8410f87ba1e543c886f9053e1e34221819d0f2619ec087829f0f1a1e4422187950df2121c109804d03aa1e6417f87e906d20fa419d410f850200044fc844b085628a40878a04850301340ea87990fd2030452742098a2a1e4414f878d0e761e6422189d7019e04f42918bc5089e000c435833f042622e4324825105fa07d42af8869155105c65778024821f00dc38c40c1810e126a02ac19d0f2a1e4c33d879101fe0a7c1ee804d03aa0dfc37c878d08861fa409a80550e7608bc4348a4880ab1fa409a879907c20e1c17f864b090e084c20787b513ae04f419f8bc502e20cec1a4886b071e00d407780b7149e21a402a888d124e030205bc29903ea23fa026c3dd06fe1e543c886f9053e1e34221819d0f2619ec3ac804d08a6117c234879905fe0fcc09a87850e7615cc4eb87d113de103434b404d87ba0dfc14f878d0f22110c0ce87950f2619ec3ac80b7047211bc02682370e7615cc3b987770daa0822026c29f033a02dc5bf87990f26089410f885d047216d422b810f13a61e543c886f90f1a110c442867b0eb22b644ff803b1632262c07f88f30fea317450589a9009a085c2cf897906962d0c1628327011e25741418add0cb20c6c0ee86690eaa296c5438af707da2f7c577404d833a00ec4ff829f13161e543c9867b0f2203fc47987f518ba282c4d483dd016e2dfc3cc8225043e217411c85b508de115c08789d30df21e34442875915b22c641648a87050225e41a58b4310920b144ae808f004a0a0c5778add0cb20fa43ce8b790636077455e81ff009a0e541f6404d8f320bfc3c68791088627ac243811b04260132140c79905fe))) (q (q (ReplayFast.packedGroup 6 0x1f544e681e50ece26ec16b4157804a08ac3cc839111a614d41898869022204dc5768453033a02dc4918793062e1f3414f878d14a21e5437c867b0eb2055c39c873702c211843c68a510f2619ec3ac81d503a204a40cd83d102ea17d42f58727083e214444d89f90f42072423a4157853e1e340ce87950f2600941158799016e248c18b811106260e44469886914a2147c37c84430eb2055c0ac846083cb0fbc37c844309f613745c7808b0db205cc29687a7118a1a9c1f5848108f9078628f86f908861e4c3ac815702b1072627f8b8e82eb1e344eb844f080614ca0b0c053179607fc4fc844b14521fac50241598252275c34641578bea107402984130ca50446012822b0722234c286831310d206ec0d540b7804a1e5c4918798809b0094115804d0f320e441888855095e2fb44698381131e02da06fc7970a3e1e641c08419072208ac4c788d3033a0a7c3c689d700e204f4554820d10d102de3cc87970a3e1e5437c829f0f1a110c0ce87930eb22ce4453811b075615bc0b880b70c822dec09e845f13ad02de3cb851f045606743ca867b0e921c6c335894303fe27e41148a2900f628f4565404d92461e62012c29f0f1a22140ce87930eb227fc01d8b190f2a262c012879716ce01342d0846912b219f454380df16fe25e4281884718ba0d2c50589a9016e289c5a180dd13ce08d447940df8f2a01343c9819d0376143c045845307c605640ce829f0f2601342d080250f2e06ec516879512b2037c11b84ad08be0874229821b0a3e1e4437c878d088607543cc83110e92055c4eb81110fb22ddc3f0871b0806058422741598b8a05d41bb80a70e460c7c0ac83b282c314940f041118f320c440ea83e30d1a15e41ca811b12ae308a06fc0250f2e1e54026867d150e1e4c0ce85a112b22d9c3c8829f0f1a221433d89ff00762c644c580ff11e61fd462e8a0b1352037c4bc80dd144e2dfc05b40df8f2a1e4c0ce804d0b421d64012879708d206ec287808b095a117c229851f0f221be414f878d08861d2451683e307b2275c08881d5105217140d88377014e294452780df0e460c7c067867f11fe07cc56b41118f320c440b087970a3e2944286839513ba1f841a98401080604442d64161974215e41ca83c88223153c573404d804a1e5c28f8b6715361e4414f878d033a1e543c9867b0eb22b644ff803b1632013430d86210c462dec543896912fe23d427b831902362dfc4bc8503108e31741a58a0b109226a45ab81c9053e1e340ce87950f2201345bd87990c4225a401287970a3e188c4bf84f70236115437c84430f2619ec3ac8701062204440dd8a2d02c2075461985c510d20a640ac89d882231e540ce8793053e1e343c88443004a013411b87970c4623d45bd87990622055c31089690a3e25fc27b87010236115418c875913ae113c00181e50f320c4411b81d5038e074c088868d0f12066c0d083950e3a12d42ad834306b60d5401b8acb124e298a0f2c7e9026e2f143cc877f0e461124101820f089a2d9419f41c995d61dcc3bb86df0daa0fbc0e487910f1a07540e88bcf171e241c27982a30d620eb20e4c1c910b22d0a0e4c3bb138622b40428ab903921aec0f241c996fe2b644888bad05062b740e48bc50b110796237869c82c30b6436b899a82af1e5c28f87590bea107460b805303e6104c3264111846e1e3461087fd0832275c57f404d804a2d9c3cb89d315361e4414f878d110a06743ca87930cf61d6456c89ff00762c644c580ff11e61fd462e8a0b135201340888225043e08e4334885d0b6a2a1c5bf897906962d0c42482c512ba023c55c828315ba07740e48a5b1226243a094c6f908861e4c3ac81d503a2089a088c04d033a00ec4ff829f13161e543c9867b0f2203fc47987f518ba282c4d480250f2e147c5b389d30df22a6c3c688850eb22b6458c879916fe04440f2829f0f1a262c3ca8b19033a27fc01287930cf61e4407f88f30fea00ec62e8a0b135201345bf81110f322d9c3cb86f908862b640ea81d1120e05842cf820903360684151832707d20bb44eb8579023605c454380b712ea27e44bf8a290bf62814094815702e508260ce8795053e1e344c58b1913fe00943c9867b0f2203fc47987f50076317450589a9009a2dfc088844303aa2cd41ca87990a1a0c4c18a8a9483cb25e41a580dd144e08241938bd90b3e2fe43838513150e0f6448883bb13862eb4456808505062ae456e81dd14b623640f2420994162d9c3cb8a9b0f222b643c98171150e2d5c42489c3016e02144568975086e28bc1488add05062eb45fa8b4083cb0b1458e41718f2e10fc1ce4161853e1e343c8879513162c640ce89ff004a1e4c33d80ff11e61fd401d8c5d141626a40268b7f0222110c0ea8b350e72074448389470f2e147c5b386f9153622143ac8ad902c22fe42b7870715d6144c543811b0ac60f641f78773122205942278b57164a0a2c51383bb138622b43b38085175a13ec55c828309ba2b743558a2503921944296866313d1058614f878d0f221e544c58b19033a27fc01287930cf603fc47987f50076317450589a9009a2dfc088844303aa2cd41ca81d1120e1e645b387970eb22b640b881a105460c9c17689d70af2079418b87cd0f5a2a1c05b897502c1079608d8a9b053e262c0ce87950f2619ec3c880ff11e61fd462e8a0b03a2) (ReplayFast.packedGroup 6 0x96012822b115e06743ca87930cf62b644ff803b16320a7c3c6804d153a242c05b879916fe248c5b389790a06211c04080df150e0194112821f08ae08e42da885d18ba0d2c50581111686094c55589c315de0d744ae825e80cb0a7c3c68795033a02dc01287991246037c543808116ce2dfc457803b009a2a7448589ff163201941118a2f06960442032c29f0f1a1e540ce80b7004a1e6449180df150e0204115839111a62d9c5bf88af0076013454e890b13fe2c64081838116b20c4c09b886908920d2c0888b93172a162419a83330e1601e40328bc502e617740cd80910185040e14f878d13ae1e540ce80b7004a1e6449180df150e02043c9822b0252262c4bc8503108e18c45b38b7f0a3e22bc01d804d153a242c4428ad913fe2c6425a88f301ba051c5058b57164a274c1a58a270222270c4db8085175a03041628bbc81bf1e4c21f813c810306743c98025045602dc3cc892302520a7c4bc8503108e0e444698b6716fe147c457803b009a2a7448587950eb22b644ff8b19062212bc1c0837b02ae2a1c0ac810f044a087c4de85b510ba274c62e834b14162d0c55589c312ba2eb455c828315ba2e0449680df16fe00943cc892316ce2c643c9819d0f2a19ec05b8311070205640878225043e2174457803b009a2a744858ad913fe0a7c11589790a06211c4c5878d0722317450585b506962d0c555895d1572055c54389c3175a0a0c56e8b81125a274c22f89bd08ae22143838103037623cc5168907058a09945de8a5b073226d447081cd11ae057c577854304a6020206fc71b0cd607fc06f8a5b136a07340af854311ee2e645c9890f06b628f4139889f124e21a444640df8f1a221456c8af711b22bbc5de80f301bd056628f87590756229a087c025115e2b640268a9d016e1e644918157150e27fc14f822b12f2140c423819d0f2604a4188838118ba282c5ab8b2517da12bc1c888d316ce2dfc28f803b12161e3458c89d70aba043c3a4819c821f1c6c33581ff02b21e641888b7f136e1cbc0878341040e09720acc165021e1624036889f16d5055e3c9819d0f2a0a7c3c6843f027b2fe41ce41298722234c528898f062606ec4a04111853e25e4281884718ba282c5ab8071138606145a1407195b22c94038879281bf23cc06f410f953a2a1c4ff829f12f2140c4238c5d14162d5c4e9879301a2043c5168929120e2ae415189c30109043e543829f0f1a221456c879313fe262c06885d1145a23cc4838ad50faa027c5de88d90fe22b745c081b702be150c57a88f681bf25e44ff898b052d030656c879311b21fc456e84a115e6077205bc0250f2e248c3cc4071810a2eb40ae8291115a2612026c025033a1e543c9867b0eb20a7c3c684430df2013405b851f00e21904310862312fe0304087838501be043c1c28793004a02dc03880c1033a1e5431186410a3e0a7c3c684430eb20c5c47a879908be0e440888a9707d22844182838b0279037e3d684190dbe1b541f78799022229441b3815901be11bc1d1869d181e0fda087c793004a013405b8071018206743ca8641053e1e34221822b0cf61d6409487730eee1b543cc8391022214d44698a51026e0c4c4ea8aed08a62dec08787930bea1a84210410f82b2043a094c3170a6a1e62060c9230f3101c605b851f009a1e54012819d0f2619ec14f878d0f32248c0888a5101820e141b381290f9a1c6c335894303fe01c410f845f02c20fa4108859f0a2101c6012804d016e08ac3cc839111a60444060838506ce0a7c3c68a510252067449187930f9a147c38d87590832250c33581ff02e22a1c3ca867b01fe23cc37c89d700e217342e98197053e1e3439b87390f261e543d0842302ad065e37084b1095a25fc27b875502360fbc5084171853e1e34528851f0f2a1be4221819d0f2619ec3ac8159081605c410f845f02c215bc575811b07de0834087417193ae113c09e855b05fa109c329897f04261bac3d641618df208ac4fc844b1452281451e8037175209641254129870a00943cc892316fe06743ca87930cf603fc479851f0df21d6414f878d0e0e1c140b889f9150e1b843b987770e8e1d0c094816102ae275c2b38c0f01cd05863ca8793033a19ec37c89f90dc21b8c3bb877313fe0a7c3c6888501fe23cc3fa898b03f225e406e8147141600ec012892302e22a1c2ea8b670a3e110c56c8b1913aa27a40b08225043e21744e98a27058a2d7404f839a82c31e3422189d50dc619ec37c89f914520e144eb80cf0ab600dc0b083850eb2102c2048b2103fe1a441258483032d0586227843705fa2564292865282af1e543c986e3053e1e3439b819d0eb2009428f879912460e1409489ff110a1fd44c581f912f203740a38a0b007617545b38b7f15b22c642ae85cd0f5e27a44e98a2707d21e8c5ae830512ba1cac1488b2115ba1a441418197013e16cc16241298f320eac18140c18f32044409b829f0f1a29444ff8885033a1e543c9867b01fe23cc3fa898b03f200944bc80dd028e282c49180b7009a00ec58c8535062e2bb43e68453150e17540ab859f0ade144c575811b01821e3444287f5131607e406e814714161e4c3e68a87144e1a8c56c8b5d07de046c5b387990722110c3ac81d503a204a44a381e10c7a158c0b085f500a61cb4108833c82c3241c3bb877313a62dfc4428165089e)) (q (ReplayFast.packedGroup 6 0x4f4040847b176e2dec3498bb0802f27fc01289bf181e241c56980a3056e282c3cd813502ba2a1c54d8b5700fe17543c587950df22c6442c89d3012601cc0dd8b2d16ce005c22a83170e0a2dfc4fc897905d6259c5a189c302ae06743f4850d0f1a016c0ea839510c60b645e7813d08f623d44b48440815b1f5c0564093832e1e4409a802502e22c644ff87930f36003c00989bf181e241c0ae8ad3150e028c049837f12f22d9c17587d7015a1e645bf8aed020a043c0c289b70355043e01281350026003c3cc8aed020a2dfc0cb8a9b0f361e443c98171181e057454389ff137e241c56980a301261f5c5058b57015a0dfc5b383850f161e5458c84550376291c0cc89c300e21f14064810f13f206720d5ca9b14162d5c4e9811712ce2d0c4e1807110222d120cec1bb0eee1dcc61b87e909e624243c6419992f21e544df8c3702c1024e01281350f36065c3c8879302e2303c0ae878b137e241c56980a3150e1e5437c8b1913fe004c0dd85510eee1dcc3f484b703aa024c1ca87d7015a282c3cc8b7f1002177c11b878d01022e842218b8f103e15c4279811b07f606145b3834b16860eb2049c7950f36005c0098097012614320cbc1970f32004c0078aed11d1065e1c8879882e31e6c3bd879482cf2bb40f3405f80da017c0b34165950e22bc03f890a82c30bac3c6898b110a06f2049c0050f320c541b58a9480bf017c049415f937e2bbc0f5415d8f2a06ec2a881598c3619ec3728bb082af001409787990ef6177c54a414f8ef61e5209ec24d05ad04ce399865b065904a64df8ad3014620b43eb898b0f1a1e2c4bc888516aa07ba092c199039a082c0a9410380e6070c1e6816681e71e5c5b389b7029d039e012878f02661e34073853f0f15039e012878f0f321dec1678025007e04a407981030f321b943cb880b01ce256a081c0250f1e286c55640f3804a1e3c1f18793051e1dec41040e78b5216ac1f340d395561f24592405b93160e5c3c6403f804a00fc3ca878f0ef61e6a01fc795004a1e3c3bd80f3004a1e3c3ca877b045a00943c7878b0b8e04cc3c6813d0f2a14a42cc803f01ce022401f82f1027a0a3c3c987630f16147c3fc80250f1e171c099878d0a7e08ac3cc88a716720c442578381022614bc4bb8279187a0eac2c180d3089e016c09288a081e708b43cb40e7851e1e4c3b1878b0a3e176c3ca8a570a7e08ac3cc88a716720c441c0885504220eac08b811304f2275c391845701ce009c19b40d38f3a1e641f08311027a19dc012878f02661e343ca877902ba034c0ff85f5089e115c23786f7157a092a01fc03f0f29036e3c6878b0a7e25e44c580dd11e62ca460d80db0be5011e286837104620c7a021cb1915b900fe012878f0f3200fc3cb877b059d00fe3cc83e106222a6c543802513fa1e3c099898b12f2140c3c6878b110a28ac62e8a0b16ae010c2ea853f02b22b640ab813d0f22011c57789f116321dec40d87750ef200fc47980dd14de270c19380850bb6110c0af8b03038a0aa451c88a912d500fe28f87630f1e171c238803f16c208042cd8330808f1e641f0831116fe2a1c012878f008627f4099898b12f2140c3c6878b110a28ac62e8a0b0baa171c29f815915b2274c0ab813d14ae2a6c3c886f3115a1dec40d87750ef22c6407988f301ba176c22185290cea29bc2cc89c3064e0ec45bd895d106e1b8c15582b5078a0c8c5b38ab9008e1e44012878f02661e3422181030f1a176c29f89bb09e627a4402852d135628e2081c92902f6150c1df81b717022b741418bad15622acc3de87811129011e48381ad02060e54141833b15922b7408d8047147217942bd8bc682bf2a1c54d89c316fe2b643c8898915ba19640af8b7f0f322e041678b6682bf24b40bd8543077e06dc5c9885b02bd011e5bf879915361e445438b81125a05ec2a183bf036e011c0e640f38ec61e3c3c5853f08e203cc01f8b61149a1cc42eb820082bf2dfc3cc898915ba2e04496817b0a860efc0db81cd172a26dc4da835f039d05763c5851f0ec6171c29f838506fe111c297897704f21e742d288cb08de0bea0acc28f0279055e09e828f0f25053e4948b8102f6053a0a9c15f11ee150a09ec13d0f29053e0db83bf0a8504f63cc813d0e81051e5438a9b13862bbc3c88b7f0f322b643eb8a0b015a0c9c0a5809115722b745c0892d02f6150c1df81b7039a2e4c5ca89b7136a0d7c1db413d804a1dec3c7409193862bbc048405595de1e4456c8a8700aa053a094c0250f1e04cc3c685da822306e40da410f8f2e1c144a14103920e274c5d6858517b902de1bd838906e900960ce87950ef60092048c32104420d72012c0b70f320e441158025020602445ac41038f16043c2e8829f0f1a067405b8799072208ac4698103062621a418b89230f2e147c01282e10cd615540ff8acd06ce06ec0d5410f816e1e6408183910456234c1898869004a018c5218448820702dc3cc8391004a024428640df89e60df451740b7804a0a7c3c680b70f2a1e4437c84430f96029c25b80a50f322bb449983e9012221a40d8811714b207542fd815302e502de3cc8025012206ec0d5409180c624cc5274081846e1e343cc87910df2110c118878515da1154286839507f227e45d082f5179d01e6507894880cb0e54220404d8dca2112012c0250f1500ee05280a718a5) (ReplayFast.packedGroup 6 0x20f40db815317322dfc4da40398f26241c5698005004a26fc051861502ba20b43eb89d312ce21642fc80c70f2201643cc817500b62b4456c832715362f6401b87950a42013454389c3010a2c7c3c6878b110a25e422186f907c21f9c4c5831116321e1405b80eb05c61ba44798155026e272452780010532080c22583d5061a265c5b387e31572023c13f8add01d2176c4ff803911b203c40458099106103c62ed89ff03aa00941f087e706220a64101899711e6221442c89d3137e241c58c80f1187e29a4345828716fe0e62074c29907c21e3422187950df20e7c26d808b08f60d64096820f01d224d434d81270d961f3c4eb818c82ab0c4405b8b1f07c21e3422181bb0f2a1be405f836d021e136c1c787e10116046c0b98183169a05544348187089103ae01b80590f2a05d429087910df21e140ae878d08861e6400286e10ef62dec0cb8793120e2b4c0028025137e028c30a815d105a1f5c4e9896710b217e4063879100b21e640ba805b15a22b641938a9b17b200dc3ca8521009a2a1c4e180850ef627fc431808f04fe2c6456e86590df21b845bd878b13161e3418889c9149e0a6410180eb179e02644184197817e2a5407584da831b20a4299418780661efa0aac3e106220a641018a5f10be05545d140eb86b203ac074404d809a1e520bac78b02ba1e3429e80590f221e5422a86f9000a00943cc83e1006e241c56989bf0146185441687d713a6259c42c85f9018e262c1888a9b1632016c5688bd902ea055c2ed80a710d227fc13d829910c61e4c56c830d17660354047878502b22d9c042827f04062a1c55c8add030e075429e88290e9629ca0c3c099106105d628b815d0f1a14f402c87910f2a1c1c22a84430df200143cc83e1006e1f9c188839f09be05d426f84db073e145c3c6853d0e0e11541f083110f2a04dc527827b05321e4c1ea830d14be31343a987850772080c05b81870f2613ac37484bf097612f440384e4830f061c41481a1034605c20bac18d06221e144008bb7021e0dfc38d8af105ee05d20c6c19f0f2502663c884430f2a1be401283e10fce265c3c98753189a176c4ff85e303aa25e444289bf031a23cc37484bf097612f43b9869d082e0264525418d8f262b6404783e110b2274c54d8b190c1223644488c3f14d21a2c1438b7f0731061e3c687e10af207cc0c2caf113ad05c60dd85c5111a074c4938b4d14cd00de4838ad3000a00944df80a30c2a057441687d713a6259c42c85f9018e1e641f0878d13160c440dd805915362c643ca84b70966126425884ad006e212c44682d313fe23cc0e9878b12f2016c09a8137149e2f644428c3904f6000414c8bb301aa1e4c56c844b07aa0c3452f8085011e2d9c5fc83b9157209fc5bf8a870f0a111456e80b7163a03f446c8a690d160a1c1cc415d8cae1e62088c6f9112e0e7c25b884a817f07542ed87e880ef06ec1e78b2a80b3016432b879880b31e2c002879907c20c441d88aad13c21e3402c81570bb600aa02cc15d0a7e016409a81370e5101663c687950f22268c04586f900ee12cc3c9800507720f4c1888c4707c206ec2218771022214340e983950712155c02c8b4d124e17d43e88155017d057600281bb0f1a057409a81370e510576015884a817f204c05f415783aa176c3d8413d87a601aa087c39506d903c61f08203015d01be02d8ad0806f12dc25985c4802f2c643ca801715b600944df885913a61834049807303762cb45b381350f3611543b0890715a6028c15b8037021e18440ab89ff10961fa4595813d096e07543c682bb05b22f3c3cc8b7f022e1e2c02d854110c60624078815d08f6112c0ce85ef00dd0576495810482af04d40dd84d1128a1e3429f878a827b27fc59582c71685043e01289bf0ec2241c56980a3056e21644e981bb141617e44ff896709a2251441640f1964a1df43e480f0820b2bbc4a582cb180e0a5201bc78b026a1e543cd81bb0aa2041401b81350ec21e5437c8077096e1fa459581d5021e0e54286410f846e08ac5d04105862a1e62037ca87046500de3ca813503761e6c2a8879b0126043c3ca8025026a1d8437c81bb00e621b41e38037020a01dc25b87e9165607540e981c70f1a038c22187fd097a0db41b7818705b602e403780f9089a0ffc0c6410f826a2edc01289bf0ec2241c56980a3056e21644e9860d12f20bac4b385f90c221e5437c8b19002e2b6c0dd807310da2cb45b38077096e27fc3f48b2b168607543c6898b00b60aec071844305b222143fe875b10c60bdc51787e1178e24440c4811b164a230c61d84bf11e607645bf827c820b1e540dd8550802f1e6c0a78135002e08ac3cc804b8722302200bc79b026a00940ae8a8700fe27fc4df8c0f120e2b4c05182b7141617543c5809305c21e5433d8b190ea606ec039885913a62cb45b3800f00262a6c5ab8017020a075c2f886210bd21e645bf805301fe084c2ff83e915da045c479833f0f1a262c14e834b127e25e44428bf115a22b2c06a8bb300960b5c25b819c820b1e5422a89f916fe1e6c09a8c0f0f2a06ec61b878d0fd207545e7819d0aa21e643cd8135004a05745438a9b13fe21644df89d3181e241c41689671686270c3f481d5002e2b4c05182b714162d5c03f85d50f161e5433d8b19012601cc0dd8b2d16ce003c009845515da1f14064805b10c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec4c3405f800e08dc188896480832c645f6812504f629aa01cc31100761d4c1c88007046e1e546268b5b0072001435d81bb01421e345f688d3095e02ac002889f03fe1a6c120824307e22d2440983d70dae1d4405e4039800e08dc18889650076017c44f8039010601041c88007046e08444818b5b06220e0442a8bed131e234c25780b718461c8c1c180870f1a1e5437a83df189a03b425b80a503421e1c0ef809903e2319c4a640ed919e001205ec6f506f902ae55a8c22814308dc4b24083808e0c4401d83810722001c3ca86570f1a2dec29e86430c462dec32088f51112145c0c28574808308445ad8391000e08dc3ca8311189a21fc4698c230e462b0c020405f800e08dc188803b0ea607fc1c8808304220c4401d8381000e1d4c02381ff0cae08dc257839117da234c39183d504860e0c05b898f10aa2d6c626820300be06840cd80a1046e07543e7838d0c82240a050c0bb0e921c7a041cc2317da234c39183d5095e090c1c180b710aa0f7c5ad8c4d010e09cc04181c70342066c04087fb0175020e02f870916de03b202fc03b0ea6011c0ff88930006229c172874900a500e62298b5b008e00ec3a98391000e08dc5f688d30de207fc3a48053017a03f4003823717da0e44469872307aa12bc22986f1048609040ff83830cae1e3418880b7008e00ec1c087530f2a101c029844f01061b5c37386e30dd21b4c3c381bb00be0284055803880bf2a2423d84f909c2178c02f4083808e114c00382370722234c5f686f103fe00ec3a98053095e090c12086570f1a2d6c1888795189a020c428868100ea0d8c35286b50f0e0c3c0dd87730eee1d4402f84ff151103f62318b78817b1cb4453405d846e1e54458861d0c3e2fe41228bed11a6258c2254047877a1eac14d829903c500ee0038797046e0ef41c88bed11a61a5201cc0e10179001e023800506220f7c02e89af0f2e00e407e878b072200ec188850b114e046c188805d04560e440028039000e07fc5d58c4b1845001e18883df00ba26bc3cb822b0422001401c81570e9220541ea8b1f03761e54029872b0e4a0d543bd80070b8a11743e740fd8016019c3ee40478f1a04bc2b2403b8ee61e52003c0650ef61ddc16a81af100a001c040857680730c441ef805d135e1e5c00280a5001608ac1c8879500fa12dc46980a7130e1d243c5881503fe014c611800101423134023803b0dc21b8c373802503762c044538bf500721cac392886f0526069202fc9f70e4a229a02ec00503761e5414c829b149e1dec2a8801f0cae00ea010c791045600841ef8211072200940dd831100ba2c041d3805f095501f63ca86f505e61be43c8822b072208441ef831117da234c391807c806f06ec07e803b109604dc01b810b063d00de0dd803b01fa212c09a8137021600dc3cb83bd17c5042e07e803b0376212c09a8137002a019c5b5403b8f1a1e2c07e81d50342029c052831f0076068411588550f3100ee3c8803708861e5c08387e102360cbc01d4107872a143207ec77b0f29007e2e287e9026a21a200dc01f00361e5c0fa87fe81e3050c3c640ed81da0472030c78f037609da02ec7910f32229c59c802107be084403040218f220e4448c40198032007c010805c81d706ec194832b03ea058c22440e982a21e4a063c99d01d61e54074879718261e2c3bd888501e21e3407e80eb01d21e5c3c588850f1a1e54609877b0462031a07ec30b0a1a2b8409c810681d303a43cd800503761e543bd8a350f1a22143c540f1800a004c02c40e9800a03a4052806705361f72074c005001603a418f815b0f1a22143c540e98456254407440eb825e03a652a878c818f00144ce80a70f7604ec0d440b18aa21e6a04cc7930ea61ada047c3b9076a020617484d680cb272429f884a80b3005454a404d896e12cc42540478456056c18f895080732f543ca86f90e92014c3cc88a707021cac39287170192145c51189f910de1b8416c87770bb21e82005c0050f2a002c01b81bb0142152c46084c5012a04dc18e877b11a100de607800b8f2a1e44005862308a2086410a821702ba1e3422186f9000a00943cc83e1006e1f9c4838ad3137e028c30a882d0fae274c4b388590bf2031c4c5831100b22a6c58c8b1f008e17642ed80bf0bc627fc09a89c9149e2d0c3c5897900b609ec3c2842b092a0a641018bd9110a218c3c98ad9150e267c47983d5061a265c5d9808f03da31340428b6704fe2364370877315722b7437189e910e600e441e81b702a62e640c58a69050a11b2023cb1f0f2a1e44311845107c21e3422183110df20e7c26d804d0f1a1e543c287ef026a1e2c023854100c9013605b878b021615042208a05072a043c39c8c23169e234c14c820304f60f5452f879307a631340a786e102e20bec0d0818c8073296c456815e80171e64188819f000a00944df890715a6028c0ae882d0fae274c4b388590bf22a6c3c880590f3205d402d8ad117b21e343c588850f2a25e429080370c2a031c1f0844313160c440dd86f916321e4c56c8327009a2a1c58f89c3010a00e409a84e90f8a045c05f81110a1a2d9c064848f09b60e3c1c48ab9011605cc0c081830326162407e8bad04fe2b744398099046e02040a780b115de2dfc4ff88f3059a2bdc005815f032902662868389071e2d9c5db8a3708f62bbc1668af714b6) (ReplayFast.packedGroup 6 0x212c09a8080805700ac017c02f02221e4a017c1110f2a009c07e875d0c0a1e4411585f70dca19c43c5853f0e66206c3ba877900a21b84313861f0c5618743cc8005072212bc124823f048e00bc3ca83110f1614fc07e875b004e19c401885810afa1644402852b01d21a7c22e83d300ea02342aa807f019203641ed402f9496156c2dc8517028e0844212802e811b12ec03a80d101721402028c0270f2a1bd201dc09d01ce1312011c073050a0a240118c3f01c1002e07e8005013a002a014ca871199009e3cc83df0f2a0c44041829905360a3c52b800501b602840468b670772315c3c5805104220e444538b39045605242868095010200a401380090a6200ec41140099672046c24f86410f320f7c188808305321e34083829b149e1e3c3ca84b3051e1e4c52b8b970df2010c4bc8503108e04ac0028b1f072a262c07f8a2911e602640678b67023a002422440518f2a00c44df86330f2603f458c879100161e3c4fe8b9712f2140c4238103023d00ee01d82a705de0ac4028806d031e026a020c83d18ca0d4402041498f320f7c580414784c61e4207ec0fd0f2d051613f85610f25050e4df8b6d029a0512091c3451592048c133412982521e2a09ec14b165e2572098c609057901ee01e831f116a01ea085c3110726042a06aca9b13862d9c3c880d50286021456e8ab9170224b402081b7039a2ee44da8c3f163a04c409e82bc828709fc5ee813d82222b6202ccadd09422da43cb879916fe200c02c412795b61e4c165895c8207274c5424019825e288c00c80c9078503ce01b800a81c3217c08181c0819b25843cb403b8f2208ac01d40cb8f16032c06d879681971e4c37486710a7e1cd45ff813d00fd00263c28033016e1efc06580cd00120382021c79907be0c4404182990f1a041c14d8a4f13fa25e43ca8031137e241c0b0898b16aa0a3c3c98a570f1e2e5c28188470c6604ac58c8395110a033c5b3804301fe050c4798029023a0202021cb670fae282c56c8a8716ba1a8c0d982bb0f262dfc31c864115662a6c4e18085175a2afc55c827f008603cc09341438f320f7c188808305321e34083829b149e27f43ca8031137e262c31989790a06211c3eb8a0b051e2b6448381610f26295c3c78b97150e2d740d982bb09661be45608b5502562c6439c8737072a22140028b7f01fe28a43ba88f309e6047422480330f7e13fc3d1895d157224a402081b717022b7413f8abf013d04ee3cc83df0622020a095c0cf0f2d049e5bf8799013e09fc0218b81125a01040db81cd17262e544da835f14ca0af208ec9fd006226fc2de80a30f322c641ef83110a1a02544bc850b0676037415a8a6f023d04561f1808d010e1c8c09581150c32230a02cc92903f60102009c01300b10106093811d02f100fe01f8040800f001c44040eb804a03aa00fc01f0f1d04e60128b2c825f0094622412d836624e2094c97902c1049e0938542804b0094002403f807e0012093c5bb000e0efa092c2d50f3503ce00380f2823f001c0a3411d800e05ea08bc007059d04460038aac821f1a043cd410b800e21c207ec007045903ee00383ae81db1f943cd40e7800e069a015c0070055036e00383728153001c05440cf800e08b205ecbf90f3502ae00387c08143001c4f04099800e238a048ca990f3502360038a8c811727ec3cd4087800e1bfa041c00709150206003872880ff001c1d8407d8e0a1e6a03dc00711a101ae383879a80bf1ddc3cd405d8ee61e6a023c0070e8101164c5878d0f2625e406d80dd03e623cc374806a80831e444578a9d150e21645a189c3175a26fc55f8149177a22b45e4402d805a21fa003c0070f3100ee37b8260806f029416f403181ce0012017c08d14da112a003c7950622067c3c980070ef61e3a010c78d16461782003c3110f2a001c11b80210f22186c4b2878b0f1a00140dd802f072a0e3c01b80210622001c11b80310f2e0ef456f8135026e1a5201bc44307c200ec08d83e1062202dc4b280050f1a1e443ca8041000a2c7c01c803702ed01063cb800b014a00dc3d88829134500ee3f081d50bb6055c00f80a50532002c492403985ba093a018c7950f2200143c5800b08a62dec0e88c0f0a8a1e0a017c0210622001c11b800506da234c2fe81370f2e002c00a80aa80431e2c01c80310072001c11b8bed0722234c39183d5000a01f418880b7095e263c02f8025120e04a44bc8b1f008e01743c681bb04222d6c5b380c716fe2ce44538b37023601ec212803b0c82240c010826105de02040208b1915b22a1c002807f0baa2bbc4578a9d16ae2c940a58ab90f1a1e5408f808303aa224c0be8045005e07a2041c5790afe15ec42e80830ef627fa041cad9150e2a745ab8b251316241c5aa89bf15de05844e18091175a2b7457b8b8118ca296c09288e111ae2afc5de4041913e261c43488cf00ce055c04587ed09ba03ec061403b8072084402f878d000e08dc1c88bed11a612bc1888b3700f6109459c811b16fe00144c7804700ba2a1c03f8025120e04a42ea897913162d544df8b5b15b206ec5778b6700761d4c58c8795018e3134067857f0af621745e38c07157201043bd8794808327fc0b08b5d13122b745c08c650fc2075400f89d3157e227c42c809f03fe2bdc52d89b500820734304815311e62e6437483f1145d01ee00286f70476)) (q (ReplayFast.packedGroup 6 0x6cc15d878b000e2d9c3cb878d08861be40058793005a2f0c3cc8b7f009a03c408d88110b12014c0028797001600243c781bb004617140ea802500fe1be451a878d08861e4c0168bc3000e1e2c3cc804d01e2046c408858907d22dfc4ff89bf131618cc48387d7141604a44bc8b55018e2afc0c481b305762d9c18b802f006228444fc8a9b0fce2ecc58c809280a7014c0028797001600243c781bb004617140ea802500fe1be451a878d08861e4c0168bc3000e1e2c3cc804d01e2046c408858916fe27fc4df898b0c66241c3eb8a0b025225e45aa80c7157e06240d982bb16ce17dc5438b41139a2c640354053810e2a1c5a089cd163201aa026c00500121e3c0dd8a350f1a110c003878b004617140ea87930df21e5c016879907d2251c2fa805d0d921044361841b083e194403b8053009a0c5c5d3405d800a1e4c00580090f1e06ec011802500fe28d43cb802d0bea27fc4df898b0c66241c3eb8a0b036604a415d8ad912f22d540638abf0312034c09e89d316ce0ea405d8813150e00d458c808a8047001400489ff0f1e00944df81bb146a262c319807f120e1f5c505812912f22d540638abf03121e5c00b89d303660aec5b3878d08861be40058859096e02945d8886916320b8c011879315b21e1403780ff01a62a1c479813d139a027c55c807d15ba1e6402082bd07d218243f3891f123a2a840f680b301f22e4454d404d800a00243c781bb146a1e342ec857d0a65008e3cb800500121e3c00b886912661e62009c005001212dc4fc800100c1001e00280090f1e06ec4e4884b00162ec4003806f150e28d43c6802500fe02fc37c804d01c6130447981b113fe26fc4c58633120e1f5c50580c712f204a406e86a30026034c56c802316da2afc4e64013800a00243c781bb1392212c003806f150e27fc01289bf146a18cc03f89070fae282c09486a30366175404b800f00421e5c3c680bf0df2013407184f3014e2c640098b670f322dfc576805d02020b42003c00516ce2724004878f037628d43c6807f017e1be402680e3001e00843cb84f3012e001456d879300121e3c0dd884b014e009458c801313fe26fc51a863300fe241c3eb8a0b0f322dfc5768101025202b41938006812f0014004878f037628d43c6807f139202fc02687971096110c332801710d200044b4878a81172ae44ff878f004a26fc56980a30fae282c4c588f315b21e4c42c80c717e2027c4e6807d15ba022c0208aa1026100ee01d80cc80f300143cc81bb004a04bc459886b05fe05b40b78079068502560b6833c803700143cb8b69003604bc4018093968a01aa048c1d3171100a60028a9d15b21e444ff878f004a26fc607890715a6028c15b8a0b0052040c4e281450f26059409e8add0cb2274c4b380c70022023c5b38041007e25e45aa408f86fe2d4a011c0050376009457c81d3038e008c1e68444811b00143c781bb018a17140e98bf681172dfc56e8bb900d1009e1c8802706260dd2040c00505ce0202044c005037604d442540878f2e1ccc3c9802d0dca101c0998045089d02163c883910422219a041c10d000902061e581be809f00140c1801d01ee013c1d28bf680ff00140048c0e80fb08f40c480d3028901ee5b68050800f001c0824077800e049200bc007002d01c6003809280ab001c02a879280df001c0ac879a80db001c060406b800e01c2034c0070521017e00380f480bb001c16b4057800e043a024c00701d9011e00380bc808b001c0484043800e02c201ec007011500ee0038c14806f001c432879a8063001c03e402f800e01aa016c0070951009e00380970f350086003805e801f001c02e400b800e20bc3cd40098b1a001e3cc8009000e1e3418883df01060a640b4856480130a6c0548798800f001c0888792800f001c004800b001e1e641888391004e142c08d802100861e2a013c0070f2a002c3cc821107be0e44188800f0966176c11580270dea00140a4802d09b6137c01780270f320c441598086805f0814091899300da2a0c1558086805b00143cc800b045630441778b1f00161e6410883df07220c441158027009230442128bef055a0ae4135826f04e209d405580af02e6023c08980d717f9003e002878f001608ac01b879906220e440738c22801703f4002800b0f22001c2218009004e1e5437a80fd0bb612cc4d18ac1112e1abc354879902220c443c5853f00862f5432484870b0e105436d400b81e61e3a004c10b0f31001e0038005007a027418f81db01120452003c005181e00bc0078a870076002400589fd0f2a00c44df898b0c661e2c3c8853f027625e43eb8a0b0d4602b401382ab0f32001c4428b7f062219c407e8b19022e1e045ea80d5157e0374022805711e500263cc822b10aa0e441888047005a1e643c58047045621541c88311001100b613682110059002607388e914ea0022028c085024d00ee01387950dea00c400280510076241c034403b800a014401d879880d325e417589bf13a6216403b896700dd0146028878f13fa00140138795006226fc3c589790a06040c42380690f320c441f08393019501a6175890700d201ea028c795006226fc4fe88f3101a040a017c79300e60a3c013879305420f0415780fa8057037c27985ec801f00bc3c7802b000a04dc008800f152900ae0028799062200bc3c781bb0056) (ReplayFast.packedGroup 5 0x241c0dd8a35137e27fc00b8003025218cc3eb8a0b15362f645bf87990b8a074c0ea878d0f1601940d982bb0612001c3c984430df2002c58c801b000a2c640038793001227fc3c78025137e06ec51a863300fe241c3eb8a0b0366005c001812905762b64193813d153617140ea878d0f16019422186f90016186c372802b000a00243c781bb146a009403f8907131625e45aa89bf018e27fc55f402b976601f402c804506fe1cec1ab401b950e0dfc05b89c301021cec01c801b0d1a22cc016807517860d5c4eb86d5082d008e58c806c802f001400180090f1e08bc00b886909d21e6200bc00500121e3c0dd822f003e074c0e3800b000e1e4c11b802501fe000c1bf8081146a1e3422186f9008601841b480671166030c3cc8079032203bc0274007800a001c00180090f1e06ec0398139000a00243c780630f09001e00280090f1e06ec0128003021204bc51a878d08861be40fe837f05c21cec003800505c2000c1bf81fd00121e3c0dd802500e6042409c812f0c36020c1fa8255089a048414682a4800f001c00b865d0dee192a00bcb6304ae00cc00b806303ed005e00280090f1e06ec0398003146a1e3422186f9001618a45d880790b89001e00282e106fe07f4004878f0376009403988b3021204bc51a878d02322a2c12a40038f322dfc00b8797001e008400184f30045000e002802b000a001c30d8a87001227fc3c78025137e06ec51a898b0c6601fc48387d7141604a4351897916aa000c1f481b30baa2c6436f86d516ce1e5c3c684430df2003c01080c7044a0e7c0ea85d9003e218455f8933148e27343c9805500d618ec279870313d100ae003861b150e00244ff878f004a26fc0dd8a35131618cc03f89070fae282c09486a312f22d541f481b30baa2c6436f8b670f2e1e3422186f9018e038c0ea87e7157e007c5fa8b45139a24cc2c4806a802f00143cb80090f1e018c4998061002e21a2011c00500121e3c012807f120e06ec51a898b12f22d544df89ff0252000c57786330fae282c0d980070c362a1c2ea8b1916ce2b644e9805e80071e643c5800516fe001c30d8a87001227fc3c78025137e06ec51a898b0c6601fc48388a50fae282c36f81030d461e5c00b89d30366175458c8b670df22164001897900b62d5443189cd028601440348add00fa2b640318933149e2a52001c00500121e3c03f81bb146a1e34007802117262e54279802b01be050441881d5000629f2003c00500121e3c0dd8797002e008c0218137000e018c22489330f31001e00280090f1e06ec01185c503aa27fc01289bf146a262c319807f120e1f5c505812912f22d540638abf0312))) (q (q (ReplayFast.packedGroup 4 0x112c0b380b7048e09141c18249047e27cc02b8359000e29e41878085084a0ac452080e48033007c00b8453007610ec01e801910de02540b5401b8f320014004878f00c6000c3c8822b0722234c4998017800a00243c7886900c1003e00280090f1e04bc4ff8025137e06ec31987d71416000c54e8b57025a031c2248067116605fc5a28abf00f62db458e813f00c6008a003c0090f1e000c3c880910949000e00280090f1e06ec00d801f03a6071c00b8003146a1e3401284430df21e2c1bf80810e7600ac03280610d1a019c2c188b303060644003861b0f3201e41bc801d006a249c0464007800a00243c78025137e27fc03f8907037628d44c5802b12f22d54063801b003e000c030806711662afc1bf808103a6064400781c700421e3422180170e761e2c03289d5090a1a342c18129008604dc04480070c661f5c50581b3150e1754351803906c20de412889cd16fa03ac58c8b6900d500ae002801b002e000c004878f014e02945af401b800a005c0038ad90f2600243c78003025e06ec51a802500fe27fc4df898b0c66241c3eb8a0b0366031c00a801112f204a45aa82bb003601bc58c8a8706fe07d4047808116ba094405a825b027a072c4598a9b02fe00e44e18b45071e2eb45be88e500d9006e0018961000a00243c7802500fe) (ReplayFast.packedGroup 3 0x4a40018a9d00022a1c4e1898b12f22d543c8800b12462df4007400b800a00243c7802500061e444578a9d13fe26fc0dd8a35131618cc03f8907114a1f5c505812917b2000454389c316da2b644e28145025a01ec56e86590f26031c4bc8b55164e2d9c01f8040800f001c4998798800f0014004878f00061e4411580150f320e44000807f120e06ec51a898b114a2c640144001800a002c00d87930dca01142fb802d006e00243c780710f161ccc01281bb146a1e3421f804900061e443cc892307220fa4108804700320014001879104220fa41c887930dca08ac004878f037628d43c680150002004418980270026)) (q (ReplayFast.packedGroup 1 0x1e4411580090f1e000409a804b0f31000600280090f1e00040038063002d000658c8005000e00243c78071002e00340dd802500fe241c51a89bf13fe) (ReplayFast.packedGroup 0 0xf2a000c3c880010f2e248c3cc40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000440000000000040000080000000040008000480200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000440000000000040000080000000040008000480200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000440000000000040000080000000040008000480200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 87, 90, 107, 122, 159, 182, 230, 234, 251] 0x8000440000000000040000080000000040008000480200000a4100000000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
