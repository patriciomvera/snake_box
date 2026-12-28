import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ca1d432825) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1161a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe21a432829) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446788f)) (.fork (leaf 0x20220438861) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ce1bc33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c6288d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x123816))) (.fork (.fork (leaf 0x10314b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15229c52889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045f8b9)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x2b7)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1d61ac3182b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744a88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1922a444809) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f8ee)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xee1bc34867) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x13225c4a889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e434839) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1151df)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de33c6584f)) (.fork (leaf 0x18628c41803) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1141f5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1d439855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14e29451883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be3646b897)) (.fork (leaf 0x1a625449883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1101b1) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce19c23827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124818))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0xea1cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1aa34c62855)) (.fork (leaf 0x11318f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x5b036)) (.fork (leaf 0x1822c457831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43282d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0x19a2444688b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16bed029c)) (leaf 0x1ea2d452835)) (.fork (leaf 0x390360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e234466851)) (.fork (leaf 0x15e2444788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1d21a432849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a22c448889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1bc33847) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021f43685d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a452889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1111d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x87)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ea1d432835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x150870)) (leaf 0x16e2cc53837)) (.fork (leaf 0xee1a433827) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17a2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16629c51883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c69897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c32849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631c61883)) (.fork (leaf 0xe618c29833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x14224447889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x6a054)) (.fork (leaf 0x1822c4568a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232462889)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728cd)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a835) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea394628a5)) (.fork (leaf 0x14227c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6785f)) (.fork (leaf 0x17a2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0x20220430841) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16228448889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346288d)) (.fork (leaf 0x102a03) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bb)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1942a835) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16fed829e)) (leaf 0x1722dc53837)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0x129822))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1101b9)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2844e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x110a1f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc32855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c629451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x153876)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1762744d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3783f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c631461883)) (.fork (leaf 0xee1cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x11718f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x6604c)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16ced229c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x1722d454839)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x14624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d439835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d239c54869)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c698c7)) (.fork (leaf 0x12e25449883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x14620c11803)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x202304588a1)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ba35469855)) (.fork (leaf 0x11018f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5602c)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19231c62889)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x172ede2a0)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ce1a433847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644a889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1111a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1161bf)) (.fork (leaf 0x10116f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023c470881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c63897)) (.fork (leaf 0x16a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1d21a433865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2022043c871) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a224447889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be2844f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d234464889)) (.fork (leaf 0x101177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10f1a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466891)) (.fork (leaf 0x19a2744680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21c434865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3446784f)) (.fork (leaf 0x20220438841) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce19c31827) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0x10716f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12a824))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b9)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x11e23445883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1d61b43584b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x10ea1b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1181f5)) (.fork (leaf 0x1762bc5582b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1101e9)) (.fork (leaf 0x16629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x13625c49883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3785f) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a631461883)) (.fork (leaf 0xee1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x11518f) (leaf 0x12b826))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x5d03a)) (.fork (leaf 0x1e22c457891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0x15a2744688b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd219431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16c6d129c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1d21a432829) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc558a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21d439855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x340580a012223846010) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee19c23827) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ba35469895)) (.fork (leaf 0x10d18f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1508f0)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644a889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac6786f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1141bf)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e460881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2644a893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219c32829) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2022043f871) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235462855)) (.fork (leaf 0x16224447889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e234467851)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3ac728ad)) (.fork (leaf 0x10e1a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x10c177) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1be2844f81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0x13e2444788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x184f022aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1d21e434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3446784f)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a228448889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10615f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ce1dc37867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x104a07) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045e8b9)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x10f1d3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2bd)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe21b435865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x13623c45883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1706d929e)) (leaf 0x1722dc4b837)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c718a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469853)) (.fork (leaf 0x13e23c4580f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc35863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xea1cc32835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x15629c51883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1538f6)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631c61883)) (.fork (leaf 0xf61cc31833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x6704e)) (.fork (leaf 0x1e22c457831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14f86e)) (leaf 0x1722dc59837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x10d197) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43a869) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c718c7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x1f22e45a899)) (.fork (leaf 0x102169) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1141df)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6588f)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e1f5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1d439865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e1a1) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16625449883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x10e1b1) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1528f4)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c62895)) (.fork (leaf 0x11218f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x5702e)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x15a2444688b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1736df2a0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ce1a433827) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722844c889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3585b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1161a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x118a2f)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e27c4780f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x17a2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19226444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x1722dc54839)) (.fork (leaf 0xe21a432849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x2022043c841) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224446889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4b81f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128820))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x104177) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10c147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1131a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xda19416825)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x367a191c2971b390c8614b8d9a863f0a5c6cc430d80163642185c2bb1a750c2615d8d38860f0aec69b4305857634d2181c2931a310aa61548d0886030aa468342ab855633ea160c2ab19f10a3e67582c1051e337217fc2c119b10be65d288d685ef2e9437b42e1974a1bd216ecba90b4d0b6e5d485a485b32ea42d142d7974e0be205bcba7016d0b56385879880c3018402d805f0d3a22545d74089811209b2090c12117550b4e76588eb1d990b4675680011d5d0b3e416882f106220cc13982cd9306261c5e342cb83f62eba0becba7052205f2162cb15175e018c5db42bf975a1dc4620876e8567344468980a38be2028c5dc42979b2a09e46cb42959b6636d4148c71917610a366d18c011b490a2e6e0827d1b850a2631a8bb2822736046bf8bf91aa904366b4810d1ad5002e0058d7b1ad235ac143800b05720aec6bd81131a5634ec6a6800b05760a4c6bd81131afa35846b18d551a9234e41628d28850f34fc5fb8d40822735ac6b48d2117da348a005c2cb02260aec69e82b91a5e0acc68f82a91a1e0a2c144828d05220a54143800b20d2419c64f400b801632b2143c28719750a5614a8cc485230a44669428d851a338a144c28919e50a2e14b8d0082270aec15c829305520aac6a88d531a7e350469d8d2b1a5a34846918d1b1a1233ec089828f0516336c66e8cd7199604ec664411399d633946738113057d0b2e15d82b9052635946b38d550586353469d8d2d058b34646888be71a250b0e6aa8d3f17e63502160c2c1198e09d466442c18516332a15fc68917550aee698827b1a650ae614982b31a390a4e15c82bb05260a3c1458ced19de339c66d8cdd19ae332c09b8cc885770aac67e42b98552342a159c2b305560a5c67f42b385523432155ccf5000633da154cd0304ee341214bc289052633c2144c28d05123382146c291051a3342148c2950522330a14ac295052e419c8328c9c852f002c6554295850e32e2149c289051e337a144c28d0512333a146c291051a3302148c291052641948318c9a8527002c6544291850e32da147c28905163332144c28d051232fa146c28d051e418c8308c98851f002c653428d850e32d2145c289197a0a2c146905f20ba3252146c00b19450a2e1438cb085130a24145906120be325a145c00b19490a266598287974e32ba005cba3194100260048c3f00150a160048c3d00150a0e0048c3b00150a060048c39001509fe0048c2d0015001e0048c19001500160028bd7000d09f60028bd5000d09ee0028bd3000d000e0028bd1000d00060008bcf000509e60008bcd000509de0008bcb000509d60008bc9000509ce5d48ba5178509c65d38ba3178109be5d28ba9177d09b65d18ba7177909ae0058ba1001109a60058b9d0011099e0058b99001109960058b950011098e5b9800a84c32dbc005425f965a002a12ecb2b0015096e593800a84b3295c005425794aa002a12ac8fd000d094e47d800684a323e4003424f91ee001a126c8f5000d08f64798006847723c4003423991de001a11bc8ed000d08c645e8002845f22ec00142299172000a113c8b7000508964598002844722c400142219156002a10dc8a90015085e453800a84272294005420d9146002a104c733000d07e6398800683d31cbc00341e38e5a001a0edc72b000d07663948006837f1c9c00341bd8e4a001a0dac723000d06be36d8002835b1b5c00141ab8daa000a0d4c6d30005065636880028327188c00341918c42001a0c7c61f000d063630e80068317186c00341898c32001a0c3c617000d061630a80068307184c00341798c22001a0bbc5d7000505d62e8800282e3173c001416d8b9a000a0b5c5c9000d057e2e3800682ab171400341518b86001a0a7c5c1000d05362df8006829716f400341498b76001a0a3c5b9000d05162db8006828715a4001413f8ace000a09dc565000504de2b18002826b001c2b080048253001c2af80048233001c2ae8004822b001c2ad80048223001c2ac8004820f001c2ab800481f7000c2a8800081ef000c2a7800081e7000c2a6800081df000c2a5800081db000c2a4800081d3000c2a3800081b3002429f800a81af14c400440d58a5a0022069c529001103462888008819f143400440cd8a120022065c4ab001103262548008818f0f3400440c5861a0012061c30b000903061848004817b0c1c00240bb860a001205cc303000902d6180800481670b7400040b185b20002057c2d3001102b616880088153065400240a783260012052c18b000902660c48004812b061c0024091830a0012046c1830009022e0a880008113053c0004087829a0002042c14b0001020e0a4800081030354002407f81a2001203dc0cf000901e6066800480ef032c002407581920012039c0c7000901c6062800480df030c002406d81160002035c08900010196043800080bb0214000405380fe000201ec07b000900ee03b8004807301d4002403780e6001201ac071000900ce01e8000806300ec000402f80720002016c035000100ae0198000805300c40004027805e0002012c02d0001008e002802b000d00860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bfc273817107fe06bc0ec8739176506be5da8433175a2eec273849709e62bfc21582730a1a06bc5da84331186243c49941af84de178c5dc84df147e143a0b8c02b004a08a401c83ff175e009c0158041008a2ed40218bad004a00d40148229024a05f45dd849715fe00e40018275176e0d1c1a1849511d605c42318bb282e32ec45da843302e2319438981af176a10cc20f850b14d22ac4263827302f227920d7c26f0bb6178c1398bb909be244449a824d126505c65d8817111122eca0b8cbb50866107c5d881af02e205b45b2881e835f2ed42198bb10c0e2d944f2881f154e142c0d744f38d5617ac3378bb90c56137a255ca6b14d209ba0d7c1af04dd1136487893285b70d0c5db417d89560094114802b176a010c0228bad007213cc5db834707fe0d0c59088eb089a1c2c0be8aff05b511365da8043175a2bfc0158229007200940208045004e00d40148125176a10cc0218bad09e6113400185108a47382c71044ab80862eb45da8aff175e08a401c802b004a148c5d88bb7068e0ffc1a1849511d612aa294c4df1771148e0138025006a00a41148125005601040218bad00720114001852310ea2eca291cbb508661444226451b919a09ca288c41f16b6127c28d8c5302f214444f5451b96b6279447583468a33239c20cc9eb18a62792092c125175508a60138041008610640158045000609d41148bb5175a2bfc2318bb28a2b2ecc39c886888ab11545d84511895e09ca287cbb5175a2eec210849709ce2ecc5da8bad15fe107c287842b09621aac1398511176a230c48789328a2727245dc45118a1a09ba287c60302ea0f12286c71103562c5424e41a982e206a413744cd87a21332114cbad1776139c5da84210a1a125c5da8bad15fe29245d88607083e2ec45d68b65078a278c0ba84af045209bc139871309fe1d0441181a90ed514365d583b9176d142e5da8225045e24ca284c9eb18aa27a2283c8e704dd13fe0c7818b0cd5113e2238bc4835b06b422744f98dce1b7227bcbad0efe1e143b644eb92fa13aa27ad0190502406a279c875176513c61eb84c489db3f947f38acb159a09ca275c6b114b1139e43a8bb289c709cc46689c889bf0e6c6138396816f1cf4578402987ee00a401c801d003200ac0128011001a02da26ecf451eb5122e7d6827f1f5d10fe81c848a816f10fc05b44d390522ec2268c3d7097910fe21f80bf05fb129417e44a9976e120c1a1449f9336268c1cb449d895e131c556447588ea410a245c47520810dfe1bf8bb88053122c524802917122eca08dcab7156a2f1a014c043175a2ed457f80290916046c4468bb282372ecc02280410916182408d849d005212a40018043175a1cf424f81d90962062413984af0d621db43d287a1083e278c5bc8b7d178e2d645d844cd89aa1312265c4c5182612ea256c4ad0d45131e5da825104aa24c2258c8750c5219ba257cbb5046e08e449844a98c8e195c25484ad988e1a92231cbad10ea118a255ca6716ba1c3455344a7905e20a224fc6450caa1a8a231c74503b32eb43b681d90ed50b6e24f8bac82fb2aa46488aac80531274245811b0c12010c5da8041006e01140158025004e000c13a8a4909562eec210802905b62eca014c025005200dc2458609176e2ebc10281ff091a05f220fc18d094d0b6e5dd8bad176a2bfc43a862911261d141fa866f08c61db40c486af05b607642d585ad04e6154c2aa841f0f9e269c3e5825f126a24c4488890f119a08dc4f4836f02ea2692255cb81176512a632386570d45129e20f827288df11bc5d8449d893a2e245d9449f83f2078c3b4449d8916010c5d68bb5008201140158027093a2e045d9449d9776125e210845f1765107e5da841f04a624c2248c4db0981122e5d583b9176d11ae5ac8bc683032d94235417d80360064007800d016e05f405f84a503010dfe1be8c1b06fd107e0c6841e890f1e843cc4481975e120c0ff447f8eda1e843d28bc6887b3f9421e8fe688ef40b4273902e88eb40f4141903e88c7118c5d5446f96ba11ae38a881e88d331d443444638d3a315c34f4461832609ca22fc8750c5219b222ac1a9032a20a2229c70f04dd10865138420889f06543b54205840a2eba226c66d18ae19aa21fc34707fe0b5e47582d6886728dc513839a83230644139442b975a1dac6338768884b102460d840a884328c451b8bb906be0e6220fc24f04e510665c08bb287170e2c5dc4401845e09ba1ffcbb7068e30741a14347868e2eda1fec2830a250fe61dc8bb687ef182c5d843f5975a21d43a283dc87e7231c49943ef944e18cc33643e59762182c05b43dd975a15fc57f876a8477278411d89e6879b1c4c13743cb975e1c443c843c984f21b943a086dc878f239c4f043c593d232044f341ff83fe2eba1e0cb6b17610ec64f883b0877b0dac1b6826c876f2d544708ac515510e2e1c589c5076327d413943a9975e2b5c3ca4395975e1e6c6318794872313d4412412b825604b4138438f931e264c137438b9772270412789c486cf0d841ae826c86cb0d9c1b2826c8713416c83542d185a23ae21c1c2d11d6d0dce1688eb486e30b44759436985a23ac2145c28b1b990d3e1458dca867b0a2c6e4433b8516371a19cc28b1b890a5614a8dbe866b0a546de4333852a36ea196c2951b710cae14a8db6852f0a5c6d04327852e) (ReplayFast.packedGroup 6 0xdc4180859f1d2d0c060038ea485ff0bfc19e80df1b560cca17fc5671bad0b06160833b065a0c846d442c18ace3752159c3050ac20acc18082c105fe163a1e1ca4917560f0c5db41278c0e2eac1fb85ff024d0d0e4f989ef06860ec21fcc911122a0fe41cb455384ee177c2ec43d5975e1e7c2a9415384f20f540ac81528aab2eb43d185548c77016c5db44f19776135427844f984f213e2286cab5156e143c286463580b62eda0b8c62f02e118ae57b8b0915e1189616488988c4736043598d7e898719bc6278674897f2eec2618c2b097d06b60d68bac88d311a45d946218f2a2eba30fc79b175d18762618bba897712ec5dd44c5898a2eea30dc827176118664118bb08c2f20945d8461590422ec2309c799175d18463b98bac86f30de45dc460f80022302140c281165d0a0e1418b748a5700144804285850a14aa306c27b0c49182e4e38bb88c13270c5dc417b85222e9c0bd42df80020b7a2fcc9c5177117d613f8a588be724ec5da45f192722ed22f3c27902a50dee1bd8bb886fb0df45dc438187022ee2047c277011d00fe13a803e840308045d7419784fa065a0fec1fd175d075e0eb8bac83a307445d6407d800601f20e6c1cd1759074e0e98bac83ab07545d645dd84f21b721a0c341176d176e3b78bac8baf1dc45d645d592622ed22e9c76b175917464998bb48b9f24dc5da434986922eda19fc33f176d173659a8bba823f047c5d5411d823a2eaa25ec4bd1775172e3518baa8b9309dc2ec45b98d4e2eaa2c2c69d17550c8e34f8baa860f21a45d942ab8d422eaa143cbad0e7a2bfc3b7404b80962ed42c28bac81bf0c8c06f8d89022635fc6c08d8b0d6635ac6b78d59055634fc1448d4081bf16e41838d6b1ad20a1c1838d690b72037c1558d5b1a860c142b082b306020b042c782ff19aa2f6c66b42879aaa356414382aa81bf34fc06f8d4080833dcc0208f74839f073c5d6431186220c6413645c781ce039413645c590e617bc33845c3875e288c1cd45c1975a14ec0ec87c5076112c62bf84b08b7f38143d38e0687b70f6c136412382462eaa16acbaf0f3e0b522decbaf072a15243d182728b1f163c6744307860e35ca021c043206516ee02190308b730c1c6ba42b3856634522b0c5611a4916de3c98bae8b6b24d45da45b3848a300c1244479891211e45e245ada01e2c5c808455b82c202a4123436184ee0d842ad45a99cae20d472c45a79ee627dc7ba45a59cae20ec72c45a3975e22342c6879a8b430014138459f9d260b24748459b903e2ec22ccc39717e20e82242c485176d080e1018bae8b2b0b244438889175e2eac2468063059516460b98bb1110e2eba2b5c9f313de2f1a265c483033a11921ddc9130aee24ca1a2c7410e9209ba164cbb3068a0b244488bae868b224c5d5430d87720eec5d586070d390c262658bba86072ebc38a81ae8587059c11442bb808e073a15ccbb5029a057c4984297870a27dc5dc4295868a2eda149c7590eb609ba146c2750ad50a2e3aa874d04dd04365d8870d105e208a084cf2106b63c8a005c28d0b220a2c14a82a91b620a5c184830300160a4c15c82bb1b2235fc6c98d3f058604246a08d810c7a344a084cd191a5a04346a08d3f1b0235fc6908d23021219e45d5410d9a7634a469c8d4f1ac204346bb43038606352418681131ab90c261868113061235846bc800b1b2516462b38dda851b37bc6f685911bba0a346ef4591855236b419a834f064f159c6ec42a9864e16441838d7905520c246b145919b1e0c1c6b98d691ad636346c08bfb1afd0c1e1548d5f1aba0b0c155c28f1a890aa614783031a950a3e18385910b2a0aa4155858f051d16561598d168b231584693458f976e16442c78bab19ce16746724591975e339c0348ce48b1f33940338ce6800f3a7c0038ea08b173b640028eda8ad32edc77383171dd10efe2b48bab1f420efc7d145699f4229247d144d9a00a07ec8034043808640bc26c902c8087010c5dd430ba0960a148264009a0a6002482a43098606353c1858561057234aa181c3090ad20acc18145698ac234a22b3cdcf17661d746e8456597621c5444388268ac7395c1518e588ac334841fb8d228abf35fc6c0855d8d8e1b04139455b8136023a2acc5730cd9155e13d82708aab15e43b945538e161e5a2a8ca2f14522f1a2a7cacb1561110e7f284431fcd153657c8af087970f2c137454b937e2ee22a4cbaf035e06d43ca454784ee1514049808e8a8b01bc03982428a87020403d8242898313045dd4541975618ec29fc88d0d3914f65318a6504dd14ee3b68bac8a73016c19f452d97561a8429685378d5a09ca29ac439087609c2299c3ed07d609b2298c981131609ca297cbb9138a31ec4e3452d97561a840c1869c8a2327045dc450f8d861b145e3450d95762adc55a8ab904e61af4285c6bf178d13ce7f28abd1fcd125e5078a1304e511de5dc82730bbe10ce1d889c686871ebc5e3422984862f8c12341fb96022ed20d7c791175d019e0338bb6824f049c1398005025505f636486cb178d05c62f1866c81231f0c3df8bc6808b2ebc5db84a90906120419f81fb017202441384025804a2e245d94043a05a40bc23b8b3b177101065038a0104e500a62728378804f2afc5628bc6804b010c5d68bb5008200d401c8045000600ac012802704ea00a4114812502fa))) (q (ReplayFast.packedGroup 6 0x7a42694813975e2ec4384861b03d2184a407c18504e520360b182409017395c4218e58892f3dcc24b8f749013058c20541bd8c2e06f42cd45118a2606342884803862a0c3c13648019e963d4a3f8ce050f5a381a3f7cebb05d23af23f6c2e504d910de75d86d91d7910d621b84348fd717fc13946df8dbe17722e6cc930b991fa638a8b1506061f9e0a486128f9720b43e547d1976220bc39647cf8bba09ba3e5c833178d1f267b58f7e8f8f3dfc7c647c387722eaa3e0c05f0e210bd617a82de8f7f05340a283228f770ec44f347b987560e623dbc5d3029e175a3d8cc5d0a751ebe58a83028f433f343cdcfdd1fdd1e661dc8598852f0a5c13847978caa158423a8657064e10fc0044435886a2f123cac14b02be0c8a3c9c83104e51e461ce8c1f07311e3e71a8e4a8f072ed42be87828f0b2bfc2da478395fe1dfe2da8c770b9d08ee2f285c883232eac30389e7047606442e5477d8aee09ba3bdc8310bfe185a3bbcbb50af616d439a815f189a19ca3b9c5e10b911dc62be85b502d614ea3b7c57105191db65d88709105e186a3b5c209037e186a155c5b918a60aaa3b4c5d102a217ca271cbb907160ec42f684e28ebf15ec35686728ebb0ec413988cd0c151d4e26d84bc8e9711b426547499772234c5a385108e8f2ed42bf8b070ba11d0630185c88e7f28c42bf85ef10f619b239dcbb904e60ec42f6860a8e6f2ec438a860716ca166a39ac15f02a219ba38bc71717611cce43885148e630384071826c8e5f09bc394828c8e5b1c3430d41d1975a07445ff81d6863708b4115831a8e5715d414647298e9e1d2c1374727834209b2392c7430e7e09ba391c57705191c860ab81730bcd1c7e0ab871d8332179a27cc73f09f11c6e2f586ab0ce1129e5d8870d094d1c6652f8a6104dd1c5e2fd88310bef134c63286168aa72ae455d827287b717dc2a943d987b20f6a388c04701c6066c01f44cd899a2eea381cbbb09b608b426046ff91122ec237dcbbb09ae08ac25e46f985ca0b7a37bc3e907ce09b237ac1cd1812073a377c207041609c2375c0a106f11b7631b85c886370c6c18e826c8db7089c1188aa68db323545da46d793022ed2245cfe909151b567e38fda8da73f1c7eb43719f7a3e641b846d19eee3e22329cf4f1ed1193e7a78f628c9b3c9c79e46479df63c422b4cefb1e2d0da61b485688c8b397473845d98bb2391a320ce311c8d18fe7188e4c8acf159c710431f863e37f22cfcde31bf9162e18f8df6865b378c6fb43018602194c7bc430185a6193c7b242d385a619347a842d3800e191c79f4007800e167c7944007800e162c789400785a60c0419680071d850b4e1698efc860318fc18086451d1118fe31e86411ce518f62ef863f1cbd177e2ec863d1c9117662ec85df1c6517662b385d91c45159e19c85671c190ce618f83391bf10c7e195831f1bc913ae516827f09d51b3e1e18a4c8d93227c38145b194a62942293cb250dfd149659285b08a072db44d44501971a2b4a27acb8d10a913665c587ce894b2e2c37d44a397161b3a1c4c4a509450cd6281850085f7149c17d417f8a4e05fa153c525054d0a3e147833485830a3c6b782c109ea361a195c28f06560e246b8404389b2010a32dc4d90cb5195632a865a8d773f8c7fa46b99fc23fd235bcfe31fe51ad67f08ff28d533f0c7e946a79f863f42352cf9107051a8e7b88f848d433dbc7c2469f9ee23e0a34ecf6f1f051a567a28f5c8d1f3d1c7ad468d9e3a3cca344cf1f1e651a1e78f8f348d030cf478342d19cfa0b4233fce7f05a119f67298e688cf7395473546799c5238f2332ce2b1c7d002e0058e18869f002c70b43359ade0caa147c335051e351a19acd431ab500268228008864f411482440df81be380217fc0df1bfd002e06f800b1c050aa617f8de681bf1994193834f066a037c1548dae8ccb0bfc6f5465d85fe37a2004d047001111d681d8474808740ac021465ba052010a2ddd0270b75195e81285ba89b3400c26c4655a00213622c7cfff0b1d15867fe858e89173fec2b043839f3e0e0a1b9cf9d06e50efe7cd848b077e3e9a245c48b1f65194e7b0864f9e9a193679d86479e4a167e787858b85a63be219ecec906790cee763833a86673b1419945699d820cb2169c0070ad2162c75f82d31d9d162e2c58edc8ad315a477542d19d1e0b42190ce8d06410c16745830486d33a1c18040078c8a0da40038e850b3e3a52003c0071d45191673786419cb618fe722863d9c5e177e70f85d99c12159e6fa8339863e3782195cd8505810c7e27a856706720cac6d38d83063d159e2b38dd289eb35b41c4cd431aad0ace66b82b28617335415940098712002418590508013002482c4389871213d4185904e89eb002482b44d989ea405c26c900c89eb13d4810458f8b1e405426c900a8b1f13d480f45618ac2404c26c90088ac313d480e438387060efc7d5438389163eda1b9c373077e3ea21b9c48b1f690dc61b883bf1f490dc62458fb0867b0cf41b882d31dad0dc62c58ee4867b15a4779433b86760cf41698ed4867b162c771433b8ad23bc2199c33306760b4c769433b8b163b82199c5691ddd0cb6196833305a63b42199c58b1dbd0cb62b48eec85a30b44196859f1d390cb60038eaa86430e0c190859f1d350c860038ea8860b0dcc182859f1d310c160038ea68603) (q (ReplayFast.packedGroup 6 0x73c17c459f8cba167a147c28f1761254e57f886092a3234c57c85d0929f0b7c1364533977614cc25e494d8af617c24a5c23f02c62eb24a4c8d317691f1e3e38fcc928f3e341b9494594da299c25e4943975e2c542a446f78dee216a4a0c92905e924fe43082728dd31ba42ee46278b26189a49dc23d04e524e6077898f11ce183a49bc05b024924d60aa81470c3d24ce47087e904e524c625e808f12510596203840d02ca07ec2e9492f879209ba494c3df07c209b22b6c56d05190e8e1dc83a2924f0f8413643c981e603b43ea83c88eab234c3a341239756048c5ee812486e30dc4353435981b6066c44b435586aa0d645e2459d8672159c29188391be10e1e1c385a7177101a6034859d175d1ace7bd83bf8eaa3e2c1df413982721acc5d5484b8f46212a492c7e10fbe09ba1c3cf73070e3dd203fcd811afe04e445f8baa80ef01dc03f48cb91122eaa3e3c6d91ed61f1c1b943599e420d64791460f8a7a232c30743559e463c841aa8bb686b30d645db46d18da20c2a03fc07f0485248e30b8c610c3124761c7823a862f0c5c5db491b848201e41234919976239042d489179c96398245ecbad0afe22f23d0c6d90f4124567f78560908b2ebc3cf87090c2506465d88891037a06420c0c1811761169672b8e590b4a21145e3490d9cce390472544ad895a2eaa379c5730519113e300880b04e5110e7f28fe70886113a230c1bd0c2e11844f2416582ca1bcc5d648f7889209c456588f692173dfc7f78f8d1fba0dcc484c6d91f99241e2f58272920b055c5d6411f823a2fbc08f490397720e045f2837a9203030413844819112166a022c063095100f65d78045176e2ebc02b848305b600f424048ff90e617bc33648fd80aa049247dc8e9024923e60ad82408827179c209840a91ef000c13948f591ce183a479cbaf04022f7410148f182ae23be1568240808b018c022435786ae2f1215ac2b5048100ee47089e4806b00ec01a81d280e30484038811c91db17cc3b4825304e508667028e070432087c13845378d5614da474c12f02622f12268cbbb09aa1342034c069176d239603f8077047d1c0e5dd88e507da1c0c29948e59776136c30e84c504560d92381c3650e050d9e1b387b891c7136c1bc48b1975e05bc103820090e30a241834849945a28d45e34609977221c430445ad8b5a21223cbc629060d0aa64138df3175e2eb46ef8839055237ec70746a58b5a1e5a1b8c8b10d490c2e18588b106e1122e2d6848a877f22c41df465d904e19721b4c43706d10cce21b8332867710dc19d4681886e1a0217fc82705fd237641382a8863f0acc413831e81bf209c06f42d3856610dc41382d31ec5176641382b30bb1177e41382b30bbd001e1598827086e001c79e458b8566209c2c5463d8566209c31e8e708acf209c15985668673209c15983388657209c159832a8227209c15981128cf3002c33c46658016199232ac5ad0ca9010e2d680428cb716b432d458f8b5a163a2b0c5ad0ac11aa618586a88d4f0c2c353437391620dca1c1c8b11f260e0a3aac30b1f7d1b661858fc085d318bc318826e839f1b641748bb8806f073c01b81d48c4f189c3aa872a8db72eac08a858d0a5915565d685550af21e8c46e41438fbe1f845d788870e2a1b6c137872902860c0a2fcc60918ee17e246fcbad0c22237662f853a91af07f4605820491ab395c1508e58918b17fc4f248c197622d7438a861a917f36043598d7e8c5b34fc3168d40917b21ec2e948bb8566209c19c85230ace16fc6f9456f8b0e15bc146483d89ca20f245ccf0d1e6222de78a88b59dea3bfa459cf2d1dea191a147c61518de166a12ec8890fc20a3a12dc25b04ba2aba457c3a10f220c3c398434f8a422eec5c08bb280c3018401f400b904e0d3c4598df10fde22bc00548b385fe002a3f7c8391bb90c2e7dc8a6d1f750ace5da82b30b060c2a21bc4370fde2ee2458cf9710a23e52457c2a901bd1d763ae8bb8915b2ed42bb83bb049a16d2455c47d08c922a629883fe914f16fc6ef48a582c6073a451cbaf0e121eb4309405180a2009401f48a195b22b54558423d847a2aba3d7c7af175d0f2613784ab0e260f223bdc77b1761227e02d8896913b2d7c5b584c49133094c11c89ea912f011c01f489393160ffa191c14902aa0c8a448c5cb028e16122e6cbbb16be1732447cc4d0cdd1ac635786b1178d22065da897f15ea17ca2fdcbab0d5617ec2dc4871989e144a027c025009e00fa40ecaf9103921ae203840501a610d2434cbb5160216d2433c2e510b521862da824d0ba1216e17982de90ab094c11c89e490a328dc5da415182be0544335423d847a2a9a427c0a704e121361a8827090971e7c13948499fbe1aec3cb88479fde3fc421e8fd51fb120f6050880c842b381410a8e068c03395c41f8e58858316fc6f9832c851f18042cd4113851e044c160483b9dfe3c523dece050f7a381a41cce05041e381a41bcbad04e21bbc02481d086870d0c2fa8bc690530ec420c83c511c220a2419c3b1083120a62fe8272904f36940b38da283f32ebc3858aaf03f2184a412c9f50bfa279a411cfc91fb120864218272903f059c0b18bad0afa1e8c14342eb97721b645d182ea903b2bfc0fd880917591fa63f48bae8fcf2ebc18187150fcd206670287b51c0d205e7168e34902b2ebc5d887090c26) (ReplayFast.packedGroup 6 0x1b6c2c68aa198a616e22b6c2930ada09ba54dc70d04e52a5e0ab85e68c43051c0aa86208ea72eec1af87529147228c42281d494f309ec1394a4b8762272a2cec1630b390136012804c94832b0c5648bc6945329e41374a01906220bc3ae4827959609ca207c40f17651b663038b6512cd195e32b843e8d1f13242678bc48b5b239c4ad440f9702103a2cec4e9166e101221bca4114510d8e1b18a4b0d1d0c2e52585ac86032904500859c85670d8c5008a410db20c2c21b82b3104e0c047c442d186c6292c16848bb9482280445d46a594961a92326c3630c991a561b1869489bb0d8c26e431f94020c7a169c3631402290436c82d28bb3280452085d88bbf280452085de8b1728042c5463d9402290431e4567940229042b3433994020ce2089ca010225148e52085228cf3290433c400b9482002c7148e3e88eb292c23a443f949610fa54ac3631e812a365208e2694ff29047124a7d86c63d0a3a4ca310e9129ee577830694f312ac3898aa6899715ec2ba8273095608f2207cbbb081e2eda22ec2790779103e5d8845708a2058c26b8a57081e30dc22b845108b6117422c8495099622ac5d7871514b62782026c04d007d0fbe33683ef05120e5a53bc6290a6e19da53acbab07720e5a539cbaf111a29c62c9895c94df0e645fa83a094bf1c2c55d89e08f2720bc3c94a5d82b2179a52ccb6512b5295e0b184d7080929562e38396800f29041b18a011e1a001a529ce631c5a1902528c2991789161e2c3876e949b058c4e44a4ba06a2d9c81b43639e6e0d8c79b89951e710d8e5dc83631e7119965208e270cc92436728890c808b01145db4a4997022eea522c671188619d215cc2890c521f0c26f415f976a0ae40af8c850be11d5e150829d04e1067e3ab819f175d290e5dc88cd13f5290670d87e51c3928f65dd84d506be12f23f2cbb30fca2ec2268cbbb0a3e0d7c26846d79e421b5c79149e98b8e283a25dcbbb13d212ea51cc40d180610224f1cbb51462278a51bc9091fb902de57f80b68e4f068c39346458c8a0da2517c64f0da128a650085bf175a086403f859c922f38d448b4a1d89ae091a50ac3d709ae2022508c3b901ba0e6a1cfc3b901ba0e7a507c36f072d28361fb811c94172edc2418313067d282651388510741280e5008bab1ad222fc19c432b8656280669f82891a8127fe37b8f1893f72ee451885ef0a952026236880893ef0eac06e839c93e3243c489826e93d330bc260432b8656044c45f8d6a93c715d42f84921962a296c578491f923e248433645dd8eb217724f0caad19022aba4efc18b0a5d069e0d281a7077927661d983a70735275e0d181a107791cde5d888950e6d25961828e611ce90c860ac840480f70de403d8380860b1b6418242d18db219ec72882d11cca1a0473c868d0642137437b869d1e320dc479786b51e86259435243698db20da24e8c6d9064119fe36c867e939f1b6416840078db2001a2d6cfd5067a3f742d686bb1f921a947e284f31fdd01660738059007d1ac65d98b790d611e86518857f0cd91a3e77f8f1b139a1a1c7a1868f1eae1a747b583711efe1ad44a387a10d49273678d88b8936f299437448ed82c210ec20548179cca24342d48816831b06344dc89b711d927262728240938f164c4bc48159762205462a8812938b2ec4443892504de1c3c26947c59c0a1f1470349c3954e323455449c1882a3f524dfc8950e2a20aa4bdc8611095187e7f28fe7159a25ea308cf211e46042442644858c3e184c0338485067d175e3088c450bad26ee08a81290eb926d64368877178d241e4838bb8936300141394959876225642ff83c4920f241c1c549ad8b2624fa304cbb913e218224d4cf210a623c8a4d3cbb7091a018c19f49a1910e2eca4cfc7130bb91c6e48e8c410e352676362899b8af619aa4cbc6bd0d8613b236cce8305623a0206fc6d901be26146fd40df81be384a4c2ce051c0e37cc6078df092f73f9447b8fe6892b12545db49798c621caa3dcc35f0f7125de0aa8272815f0904057824292eb2e045d94973975a012c15681d692e3181c448496f97760d943a9496d8346227a4b5c6370c7209ba4b4cbb700c60ee419f45e38bc617224b3c9e11912278a4b2cf571fde3dac7ee8f7f128e24224b1cddf0b3e2eb47078e11107237c419649618bf22ed24afc3b91006137a4aecbaf051606ba2e5c8890c52172a034cbad0f3e1bb42eb406780d2019c5d5495b8e2a2c5455348d1858a0b2a304c8d10c1125661d8827311c227aa2cbc597067d255e5da88c90e8d24fe5d78895060524c60c4893e923b17ac35586728d53395c14e8e588cf719ec7278e40831319bc0c4866c88d311a42908bba8c5b2eac6b4862d02251a9e4988bba87070e0c354433387061a9a182c30506650bfe17f8e128db3037c70a46a98db21aa219ec6d91f9d0cee19d8437067a3c2243ec33b1e091bde19d8f0286e73e3c1b94495962a12545d7448f891e2eda158c2b110fa2eb2307c0150ded03de07b860e90cf03cc48e435d861e0d74433493981ee24e2375cbb909ca1baa3cbcbb3111a1e5a36dc1110db5227e06d889e8e671ccc5d945e58fb6179436e472183321c821ddc3bb176925562748b4a8c4f244c31343c981f60f221acc05906b123de22588f68bf317e45dc48d791ae2eba12ec25d17611dfe3bf8bb485f3)))) (q (q (ReplayFast.packedGroup 6 0x8ea055c0e5012702ac0494bd396ca2f4a5e5d02317952f760cd819904d92f6e31e836897b330ac5084bd787ee185a59dcb3b1fc92f565618fe697a7178c5144b9997622d944438b98901f2ebc3a88bb116ca221c3f48143101d047e1fb811e97a32d945584bcf9fca2f367f38ac91fce13b44cb8ac30a152f2e7b68f7f128e0e0c18583bf1ef62e467af8f668db72eac08a86da971b1f4c5c8493b975e1d445d888870fd21ebc4ad871516ca2e3449d87df124a17fc2f582e9026e185442c818f0ce92f262f88c850ba92f0e5d88b650e1a2784104861897832ec438987d50c312efe26b8b9b925212f244dc52511352cc65d88b650af615d45d38a290e261f5447089dd1735242e7bf890a95431c34470853688b307e422c4a2b9efe3d4c4a38f6707062cc2296cab5023615ac515852e8a0b2eac29b8aa10a590e2627d85050712126201dcb650f260ec401d4bbd9fce13b454788c49753025c406c4d710190cc61de8598865f0cbc198811c8f371ad43cd4ba793e2116c1374ba59252295a5d1c9f50c152e86291863e973f164c0d74b9d812e24a25cdc7930c31256e5b288e714d2256a44acbb116ca181c44a8b998e2a0a3a0e9c1d517b2074a5cbc2a914fd2e564b18a7e91073cb454a44cf9b0204f46bf440d881a2ffc20342b791062e3a142c473099e0eb415b828497270f8449488030e212e464398b8f98da0c1a5c6cbb1175e1d444438715101d2e2e5c08bba92bb09bc09f895c97131c5c3e88272970b09f43084b838f2626743e545579fca3f9c276844b0892155a490caf912412dde2af85ac96eb35546ef8bad175635a445f830096e7157c1804b71867a3f725aac92914791ba63ea86e8881310246178402886f35546ef8b550a46001421b49b7936e19b25b7cacd11ed227e6ef8bad175e37cc41c8b4c89c3058c23984e1080918b6316832b113e35525b6cdf303ee37c25b5c8a90ba90a7613e8270832f0a740cb4b639cf2274250ec16314392d867078a7e96bf20642274b559aaa377c5d6852306021fc42af4b5387a2295a5a7cf2b15292d361968522969708ac116826c969338dc1684b45845a200a5a1c2af17892cfe6368af0967b2be452d8c6d15e12cee5778fe69673251c598cf7b1661242e4a38afa848b1ad47b5890a8487090c5fe8244966f39b41684b358a4638da598c3bf06152cbe2918640965b08b44944b2b94a6398429188d5043116ee5c08bba887f16ec21f43cb975e0a2c1e54b299e562a547a943519e420d447914b2791662a52592c7e712752c8e5518005089d2c7e7028e07043209ec3d64a539c6e294a485c90b0d492c76002855e901f203c5d74b1b860a38dc73a8a539c8224647258a5296333d9c3594b179cea0c12049c093011d2c2e6aa8bab1ad222fc2ec493b83f224ea57dc6b512121e6e3cd86a495df11242258270958b15ec2da46ed8f3e1bb42ed46e98e261ba255bc2bd024129ee1ac83bc8dc31b8438385dc92c31c345668aa88bfb17f41e24939968a23d65a08bc68c970ef41cb4603866e0b7a2f2c6030bc916b677a80068aab1d7462884e289cf2ec45b287150e6e09742c987df0b5911fe323864c88b7231c47a445996ca2ebc499895a88af27d42fc442b823e2eaa207c4df12c10afe310866a836b2384585406995de2eec53d828908b611645d9806906de29d45db406980d22ebc2418bb680d3103c5d68bb30e8a139c22b8451092a06d43f28bb1110e2b6c5748af700d211f45db41b5836a11f45db41b595de116453d8bb308ae10ac2748753081e2eb42738451092a15545d6874515f60afc59e8b430bd606d45be847e8aab10140b383f5176910ae5d9840f175a1d14273845708a2125421587e51762221c56d8ae915ee01a423e8bb6885710ac23e8bb68857116422b8aef17661d4c5dd840f08a22b1453d86310c5e12ac2078bad0e8a139c24a8afb0aaa2bb43258939156e10aa562c4d7080a059c1fa8bb480d32ec4034818116ca2b144ac4ab78dce0ba22aac555156d11fe5d68a2b0c9611fa577cb811765179e0ad85e6947315e435684c280d32bbc0348a3896272eb42bf8aff03b101a65d6873d15f601a2588c3ab0e7e2ed253dca7b17022eca586c3c3147e16622dec2d5175e09cc2c685bc94f7103c5d68a7b10ea2eca585cacb155116b613784ab0b592c0e470841894f72c0c3f28a7b17622ecc4438baf09062eda582c53709852c0e22c845717762c0c1b784d709792c0e581845908ae1d4c5dd840f175a114424a8b0509062eda582cbaf0e7a2c1415f85eb036a28c45da4b0589ae10140b383dd176923164fa88c4960711f45db45e38fc2178a15fcbad0e7a2bec034855514b609cc47082be95df1c2c304cacd13c106d65d6873d15f615540da42bf84e6154c3048aef156106d652d852f07622eb455d86ed13c206d415f4b01970e2eca57bcbad0f4615e429d4aef878213a430e4aeb959614aa55ccdf115722eba4dbc14d0ce11d363a6870f136d178e30285e295cb0ac41834ab98b162ae256fc3b10bd614ba53ac6290c6629d256ec851144a0e6a3a4c5ef0e912b4e2c18acf9462234c2e84ac593ba256a560cb8117652af61158a96901f204c2b2823d101e166a55cc523114e0c02459cf0d1e023c544594ab794be182448347ad8f5a1ed41394aa39cae1d5c72c46db8a6e) (q (ReplayFast.packedGroup 6 0x2eb415a80ed01f609e44cf871303c628a40b389e1090208f45d580dd07720e2c130816717622d94439886f0cc6215c296859b05c2274c265426184c2037418b83f914f6203a130cb3d167e07ec57a8261014617bc15684d714ae090411684b909e9098651883a502ce28c41aa82e10a4e2d4413085f909c2241a1d2c4330ced0ad65d885e304fe2e045dd834f170e28c44f88ba7167a116c59f82750aea25e40fd8067056a0da41c583a5014617bc0b184d714ae0ab45968240874b2ec41b489f116ca19dc2b683a517861c3430389e117561dac1dc83b2874b26ec3ae8a770d82060c0c78bab0c2e0ee41d244f590061662219c57b125a10ca270c6c30ad50d561aa86c50d862f1c2b58b410bf1132e29385f916a209821d9c133074b0b24090438b86be0eac3c8436981ba232c5c742b590e6058c26b8a57125208b404b82b484ff1d643ad8ba681872ed45d98ddf175a3554195896314fe030c317863109562e9c4328e6d10c618cc3148c59051209fa1aac5ef14621d741c586bd0d7e23d2182c66b1376157213fcbab176e0ee478688dd01be19945468e3b0cf6273c24a84ab03c61d645c0902317760d3c13c80fb1ad63e1c5188d550b4e3fdc5d88e4112762d94514899f0e26393c41c8be111c2166c30d88170abe0fdc2ff87ff1cf20c04092811d04e6132c7af8e2d13a2294c5b686c7067639d431e866b060a0da4051887d1e0222cc78c89cd152a1a1c53e8f590d2a1a7c7b58f7f128e0e0c18583bf1ef63d9c7a98f4906be257c116808e81872ecc13f885901862ec213fc27f1762030e0618a5b1f8a2b645738a6914d629b45d98b871f0e2e045dd8bb5069e3c345db8ddf11ba037c5468d550656258c53f8e3b14623f542d38665175a12547fb8b650bc612ac13a857511fe130c33681891c5a15b405184ed02c6135c2708e35080e3bd42e88861137a09cc2278f4912c223ac1aa822d04560ef4401894e86ab408c25f80af01aa03347af8355166d09fe0618ad915ce2ecc5c38b8120462eec5da834f18da2edc6ef88dd01be19945468d550656258c53f8e3b0cf62eb4158887310ae38b47368e35139e3bd448686811cf2274437b8ef514b6135c0b18fc51f0e28c47ea85a71fee2ec47208b650bc6392c255857512f221843bf814b089e398473a830504fe2ec45b28481123a2a6a13fcbab028213b4139870d0c363d7c41f8363143a08fc7a4822d04560ddc1af827e855f29047f3427f900629ba0a0cbb10bd617fc339818f0c2d030e5d9814101861f7c5d840c39766050442c8e6d0fca2ed424a80c3167e2bd40fd8b3d1f8a116c5c38f871702408c5dd834f16fa31b45bc8f0d176e377c46e80df151a3554195896314fe38ec5188fd50b4e19945d68ff7176224ec3e989250bc6124c23d8e2d04ea15d44bc816309ae295c71a8929098619b40c4840307be0f841b6856d014613b425d8241015e03341578355178a09fc2d283a516ca1ac4303868313e62b244f68aa113c10e965d585c70f223bd47af83a5149505065da84951766030c59f8b3d09ea05040f18af503f62e045dd8b7d18da2de45d88b65133e1c4c0b389e1047a0ecc5d8871316ca03cc5be8b79146217bc47f8b830dfa132a1d9c2e109ae149c2018b51159209841d9857b0a1e130a1d9ca31076209cc2f58189125a272a0a0c4f5092a2ecc0618b3f03f62ed459e845b17022eec1a78c6d176e28c45d68bb11276178c5f0849308f609bc13a857511fe130c33680a302c6135c52b840307be0f8449483bd045a12ec12080af019a0abc5728bc5059222241d98bab0b8e050409044819762181c24046fd8bfe2f022fac0a3011d13d65da84951766030c59f8af503f62cf422d8b8117760d3c5be8b79170e377c46e80df151a3554195896314fe38ec3328bad056221cc43788571c5a15ac736816309ae295c71a840309ea078c0768b7d16f215ac5188bb116ca1c4c5e989e10b3627745648959178e1b141a644f58cf6273c4868e7913a20cec5dd8b3d07c20f7c7e2845b1f0e408c7ea84d71e1a2edc51885a71fee2ec472085e31c9609bc13a857504da08b4120891b0ab6028c04d86110ce63d24305868d0ada1374466844f1dea398437b8e751e320c1445c8eff14fa3c547ab8f2b0d3e2a541b88f531eda3dfc4a389091fba1aec3528bcd1fdd0d364c185f481872ecc5da890f1226030c4928bb081872edc24a8bb3176a24ec23d849317c22e045be8c6d16f22f8c598834d092a2ecc5da8913121e2e045bc8b7d062e24ec5f1826f16622edc23d849317c22eec636886f10ae030a1a6cbad1226243c137816303c609e418b8bbb176e2ec45b28bd3133e1c4c11e89e115020b842938b5104c2247c2f582730996130c35686c70d862eac06183b90592048407280e70b8e0ef44a042a38c8e19347aa41e38e0e27840f185dc81872edc5188bad17622d945e9899f0e26166c47588e113ba274c0b389e10c36181c2ff876b04c62eac13983b900060d1c4c5811b05c2135c37e84f510a60a641518757069a030c5e284730805046e28685f502352cc6489890f04de28c447f86e10af6243c5d88b3116ca25625f1c5e317612f7e26b84bc94973d2416849558a1a154c2f58a44923f28c4336891f0af6292a130c26112a90bbe17782de8adb0ba40a3856c91232224448423b8c0a) (ReplayFast.packedGroup 6 0x2eca2a6c9f10a9911465d68643186211445dd859d0b9a1f8c5d948e987621ecc2b548cb970e2eca45cc3d106be135426688b3882210322aec30f0ab9229615688a4912b2abc11e876b04e5219e22786448e9b399440b88d50e99214e2278003154513262f6864301862eb44298bb708e603242448bad10ce2eac1dc80dd17562ebc5d888870ea20f4420a8b990f5e10341fb8067099223ea433c895175d172e2e5840c90b717fc4e24853975a17b432180c307a2295a419c1f7141a2e62374c6e917651d265d888870fa61d22321cbad0bda0f5c2368a568bdb01a43214457968e17b422b46db82221b6a1b9cf7b06e51806300855e874703741d1480f975e22345cf47fd90fa3c623f5cb8513511d265d88709105e1d223ecc9df0c291f3e5d788870e9e164c18147298e521f3a269cc5509a51f565ad83c109211c662a98719155d1eb62f58ba28f573c0477a8664864f1c5411e4009864e0022385c70b15511ea65d987d3110e0c1a3b7ce3b16911d3610c8b608c872ec45da8bb3092a190c59e474989a631543b6471192322c5a371c62704dd19863d487ab178d190e0618bb5176e12345d98baf110e244c487892515ce0c5c5c38c6d15f2125429085e313e209e438785dd035e184c371806702920ec43308a31176e234c15c86290a5e2eac2f58643077222a42ea4661860e198439b8baa8cc328c45db88d307721c4451885eb0cc22daa388c52f06be137c16885c68e0b28c42ba88fe8c1b17b42ff860c8dfb1d4c61984908ddb30cc25e46e9822635ac370c8730f2d1b76089832c8d873cbc21946b19ebe193a248c35f09211a565298b2b1cc2148c0028b5e8d1f29943ef86e30e0a1772340cef50cc919fe7b68f7e8ccb15a44418f0d0c8d18f67168e4117b5183e628860a8bc718bc2f146039cae39642b18a508b97104425f456d9c0a1eb4703455d86d6216a296c27307621832284c56b0a11149e07780e914e5143e53587d90dc10cee33f833a89f3273c19d44e78cfe1a0223ac9cf0d010c9e23a8326894f29f434a444594fa3d62219ca7d1ead0bfe17f8a8c81bf037c54643d39cf627421d2ce1114fd0596206816487132d545dd435d851229d217bcb8d17650b863768bac857318cc15c42df826a26ea16ec74f138d0b662e58baa81ef03bc07b42d18022183a142c51705090ad653086e885532e3c5d9428d8faa1d320afc749177105360a6815e84ff0f4c1ae42618fbe298438984f884bb019c16e41dd82ce0bda0c6c06705b103460b382e081872ecc0688631018503ae34f837101d5047e5d58df316da047c5cc40c381862ecc5da80d1031a09fc5d68bb718da0d3c31784ab074906365d88bb3176a03443e980c316ca12545c3828904fe2edc636834f10c60e2c31784ab026203ec389899f1452166c30d87fd13a61fec2fc413189562e9a097c8870f5d032e06480cb081103ae7a98f6d1efe194c59c40d181862ecc5da8bb7170e0d3c1308a67177629b452d80d1026203ac1c58f49175a135c206828508f6124c5f08f0d025e2ec45b28ef51bbe237406f8a8d1c5a38e45338bbb14b6135c5d68163055a2e1c7c38ae715b20d3c63690231f8a29b47ea85a70cca12547fb8607031a12ac0ee849508662ec444486070302139c0f681e112b61f7c49289f1051a012c0e841dd84ea161c1548a7f1c6a07741de8f5f177a06641158abd1236156c1488611036a39b422782d083bb2ec4444860716ca2eec26b8a6d097a1f9424081bd03b904be5d5850f077209742558275077a06640978abc84bb178c5d841dd953220ca0c6cbb111121f8412e86dd037a2a640c6841881d7135c5d68163055a0b7c0cc822b157a09040ee80eb03a104c65d98bb504c2299c52d80c3069e2e1c5738b7d18da2de45db80d1056a12ac13a8bad17760a1423d849317c229b40988bb10fa62d942c3860711121204253861717122a4454c83b1088904c65d580dd0772143c1de8199157a04be5d581ef02d20484097813111d20e24095450f97560ee406e8bbb050a1e441d384cb0992103406684c489972eac4748ab717891116466852b12fe25f43e542b58fb60ad21c4c68f088a103215ac0e9056903461308a671776296c5368bb301862eb426582ad14ae135c064840d175e1d4424a8bb116ca221c38a87e7036a03443f28181102a1faa068ca671776135c5368495143a12fc06880d5071113d65d887e10c0a221c0c044cb97662ebc3a88261176a125456c8ae709962ecc07487db10ce18145d844cb89560ecc5d7875117622e645b287d3110e1c5418185ff102604dc49982730efe0954554445d89da0d8a198c80306610e961568495074a2ec45b2849508662f84265890f122627c449284e0874b2eac06e83a517c2132c18b89f107f21c4422e43a597622d945d783a5110e1c542ff859b0c2a1f944218a1c89c31c4c24044cb855a2cf459f81fb02c6135c52b8b9308b308b404b824088672ec45d784e7127d0ece2c4876e86530c941948598866f09b4301859885bf03840718bf10e62200c1de82df066e22ba1d2cbaf110e0d565b28458856b219c3028bb084ff2e045dd4261892a2ecc5da80c3176e2eb45d885e317022eec13087e50fa61f7c4f88ba7055a2cf459f827503f6058c26b8a57173a0902130cbb10bc609fc5c08bbb069e2df45bc8b8716ca))) (q (q (ReplayFast.packedGroup 6 0x227c44382f6806b01a43f184951766032c42d836f01b200d45db848d03c20c5c1ae811b1769078601a8069092a2ecc42d898f13260a4c29e411b97622d9452d898f13260a4c6448a310a9a244c5be8b790fbe20dc3898a2913b627542cd887f10ae046c39a8954818f21445378baa806b2eb43f1885b06de2ecc01a822f14ae0f7c4c98bb501272ec45b289130c0627c449282ba806b3f145d680cb1072377c06c8d550656167c5b0885b00d23fdc3f1849517662ec45999023176e12345da8ef514ae058c53683e107be2e1c2048b3f1f0e39b42d3898f1326110c716854b0a9e12545d68bb30fc601a442d80d9176e032c2468be1176a3bd452b816308123d7c4c7899314da0a4c2a584431c5a2df42d388391bbe3554195859f16c22ec472088dd01be38ec727881707c20f7c7368b630dee2cfc57e8b871f0e135c005867b09ce28c47ea849308f62ccc8118fc506de3fdc60f832510063c34790822d1e321a2425d8f2f094e033434e8371006a200c60f82c911122eac2e3879102420cbc0638053048202bc5a140358616171c0498791006a2ed45188ef51f8a3fdc5d88859124a15d4336866f135e26cc4f18f4904b21d3201ac1e115ca00d444f8a1d0482181c52980a306ee17dc58b875f1e92210c22e4035975a20e46ef859f16c2237406f8e3b1c9e205c5b186f702c6002c33d84e71f8a0784572889f0482294c1bb8053162e3d2408e812506c6079401a8b3a8a9f153c30483b913d118267af8a3117563c341858f23135224ac48e454f8e1a1822185cbb11c82377c46e80df1c76393c40b8b630dee3c64797800b0cf6139c34484a70d3a0dc45188fd517562dd45298641162e3bfc78a8b4f088a3dac7bf8947061624241df8fdd1ef61aec7b386a51ea63d547f78f490c9a3f9c4d9864715961d7c433454b97622d9431882e910ca218c514871313b6166a221c993131e0a4c5d88b650fa60ca41c78a29133e276c3ff8bc0876b15ec356866e83c307b40f088870ea22b940ea43298c621c1206cc7e310b60dbc034849517662ec406c8bb70652263442d4329976a2cf418b822f1226166449283b916ca0e3c15dc4e11755047e31482f681b32ed43f18bad16a622543f1885b06de153c06e83b500d20fe45d682851f0e2ecc59990231762032c15d87d31f8a3fdc7ea8f5f0b4e32244c7899316ca0a4c5db8be108f6124c19483b907161e4477a8f211e9228cc7868e6d01b2222430384810e2e1f442fb8713071e25ac2c382a904e61fdc3fa854a81b32ec42d48bad1072377c46e80df001635ac41984cb023e044c44f80d91bf6110c5b0876e8a9723342a545f78bee2ec244ac98d10b5153e3f18bad16a6032c3f182bb176a12545d987e310b62eb45d58bb111121f4c4c789930c0e2d941498617051e1c4c1c789f112d6161c3c988e10a9d0aee5d682ad14ae135c0b184591252066c15d454f94ae058c536854f0811216e3f18bad082217b45a9483794c21c4c55747e397662e045dd474d9faa39045d88e35102e392c5b186f71e323cbc2198f6b1efe251c1858909077e3f747bd86bb1ece1a947a98fef169e3f9c78a8ac31dfe16944b2473b8af619ba2ddc01b0b75176664489fa8b77006400e883689333cbc253446f9aaa2eac6b48b0b117e111e32285a90c79104603480c2857f18f42ec85a90c8905de4698a568197032c5d985210b75032e15f846f0fca2ebc2088b2117621c545d6806917661f8c3a885bb06de032c5d78b21057e11bc0bb8bb100d22ecc3ef875114b615345da40cb8976058c26b8b6901aa032c4a28143155e126457884a103f60cd4204844709f51a564d68bae8c8707ec247c9490ba111be2088baf16422ec45d988870ea211bc5dd87150fd22eb42478b65102a06042ff848904e629b40da84d70819123e15f841117662ebc5908bb1110e123a237ca6708dd123e5d8871516ca06044ed89c289132ebc5d887150fce11ce2cd84730c3511be5d88b5d175e1c5423788c10fce11ce0c28894882311cc29082bf08e60dbc244848f0fca104461984d70979123e5d7848f0e6e2eaa247cbb5176e11f45d68473057e0dbc244859d15f22ecc4c98baf0ea2123c3218a6d07ce180c578464388e60afc1b78489084e0c2229ecbb511a628c45da8af915e217442ba853c8c0727c41fc82790b8d172e3a9822b045a171c4af459d87a2135c459830889930ba417b43b5874e0ed41ce448993220afa239c2bf13222eea228c61104f626a221cc6271ad510463f284ba857f23d45d68643177617b41e882bf0fca135c2e542bf975e2ec45d988870ea2123c40a8bad0b3a190c5dd85ed1dea2ed429088b91e9211cc21e8fc507a2408c06484511fee232c7c385a71bbe23746f88dfb1c82037c0058a311cda10445d98bb10bc62eb43218bbb0bda2ed45188baf0ea2221c29088b9091e21cc26485ef05ee0b7c15f863114021cec3ae88c710b5104671684d71c7210347af8e4f0cf6270421c841108ea1d3430e8b63045608b437b8363162e17341968113065635ac6b48d550f2e03745db86630912200c16f89d9163e180c34a48f580d2030a34acb61122d190e5c08bb28b9b38b47208bb1074a1e3c34a459d8b3a0f445dd8b81176516765d6859d177617b452b42bf8af60afa2cecbad0b3a17b452b459d975a16745d885cd0fc6) (ReplayFast.packedGroup 6 0x1176475833e85370b2414d4455877a08ba1fec4dd0d390f062168fd4875f21041394399961e26d21abcb4b12dd0d464b6826c866b395c72c856315460a641a9835685f71cc41cc40b181622eaa13dc771176907965a787ab06a204245518644834f14c42da41a590961e72053c7a30bb501860308b81177501865c3806080eb2d2c5ef406197020f5c0308bab0772018c189848315b60bec1b78aed15d22b8c1d782fb062605045718ae915da120c1b78adb00c22eac1dc806301ba2ed42e1833500c20bec0a08aed04f6018417d8bab0626050450880dd13b20eb45da83b90b862bb424181a708ca0dbc56d8063014e215c42c8075176a0c4c1dc80dd0b86069c46985d10b0201640d283bc80eb119c0d284d7077a014402c858101ea16d443081230242224c4b483f7057a0b1c47582f108c2132c4358435078207940b0807507f90cd619b833517610ebe22e836b00c22eac2548875062605045768adb0e8a01845d583b900c60a244318add0e962ed42bf8b1307ba17441d788c709fe17ac174866b03061152254c4a9034a171a254c875062605045768adb0e8a01845d583b900c62b743a58bb50f422c4c2f583ae88bb0cdc5da8a31066a2ec2208cbb514621d545da427b814e1d145d583b904f501d603a8270866b2ed45b283ff154e1c34254853106690ffe5b288c4875f2ed445483358be61e0c28d42fb95b62ba4241831300c22eac17d833702820ee41cb80e701ca0a2420a8a6f10a2018c3a58335176221d40a0874516ca2b8c52c8aa70e1a0ebc18387e5177d0ebe14882c91036235c4f283b10af2170219bc8eb12d10cd65d8899310ea2b8c19a80ed0ae619b44d78410866b2d944c9898f145223ac50542fb80c22eac0a08313014e157437d822e80c32e041eb806084130ec45818272832b2ec44928480832318a443a81d909c501861898141176a2bfc3a2874b00c221d43148a310afe28e438d81d904e62bb44304061862605043a58483176a2bfc1d7874509ae06541b581a706da2bb457482fb090605041898745075e2ed457f874b09ae06541b6836b16fa2b8c5748b7915da069c436885d10ae21645d880610c0e0f0c51d81911762069c1b5848306262ed457f81a5077a1cc402f803f0b860ffc19f858111d61dfc4308893131214f20c8cbc316ca033424082910322038c2a58730832308245a5854e80c30c4c0d3836b15c62ba45768bb515fe2ec43038335066e06941de873100c216043bf8b651762181c4128191037a22a217dcbb108ba22241e18b6508b615ac1b18585124a15dc391856f03b20bea2c2cbb116ca181c4448369090206f406682910412153a22ec31302822df45748b7909ae1d2c5da8aff0e8a2ec4444860708ba2ed431b863910ca0334098445d86c612fc1e089e713e611740ec81bd0aee1f7c3f08ba68ad72194066896a84f7069c1b584d706261d2c5da8aff034a0ef4398805f00a200fc2e185810ba21dfc2e981d911a622a40b3840704f614d22a7c5e704d908265da827500be00fc09882db0b020f6c104454b9696179a29ec46116b226d219bcbb10c0e2ed45e18b65078a20a42b589870f0506565da8313028210542cc8309097a0f0c1e08bb10fca12044448607037a064419b89e70c6e18e442e88c7076209bc0ca87b6875f0dbc1d744e390ea2c12270c21104e111764f783b10afa1172208cbb514620782053c0a717022eea17dc3b10b2e23ac20c419187860ee40c8429f89c60ec430740b191120c1a053c3130161026604c80a711e502c628f80b085370a443c482ca83cb0a7c14d827081632c041eb84111756018c5c0848307720cbc43a84e10162172c17582ed05f60b5c0d28745045e0dbc0d381e508c913861dc806309060cfa250c22b0e41126e5b28a2888bb024429d44438c2a18646388bb0882b0c4c3cc44118a3e2e041d783d7039e120c18981a708ca07ec5da8a310afe2bb42e843af89ae0f5c31488750a3e12f45d888890fca0aa21b1c7e5060d0cde4f38bb5032206f414483b10f2215f43ca83af0ba90826298877e837f06fc1048614866b019c03185848583167c5b082c1074902a60b082290152102a0d2c1a5045605cc2f3432f816a02ec1a54325816a02ec1a0430b8e0e1b7a15dcbd51fc908be1dc8a5483cb07ec0e7874b176a28c42bf8b130f5a1754298804483c32ed42bf8aff13e217420a0c52117022eea08dce6107a5035641f89b10ead032e15487f90bed03265588c65155900d601a85210fc500d65d980cb0fc600d40648bb7091a2ed45d88b651326263c1b78317092a244c0498a29002a004449482f4819b2ec45b284e0819310442468bb6806b01a401a81fb0fc612545d980cb17622eb459f8a6d019212340618b6514ce29a452d8a6b06de264c149838f04ea2ed40668035092a01a40fd8bb3167e032c064848d018629ac1c78275131a1f8c1b78a6714da135c37d84bd045a200c19b40cd85d228c42ba89790efe174443084d70df6052c4d784bd081a19b43f2822d10ae200c136814105ea258413940c99766046c03487e3006a07ec0648bad06de264424a8b3f14da0c2426b8bb1113a264c4c78293019a14f42ce40cd81aa29b424a849b14b612842068335019a13ea08dc0690822125401a81fb17662cfc53687e30bda2eb426b84150819036671a8e371c5a)) (q (ReplayFast.packedGroup 6 0x1e1c00884b9096e022c5368ddf175a2eac6b58113172a167c5d983d70ea22c540158bb107a235ac0898b95176623e43c384b9096e022c53687e502fa1c543a88887175a1fc440c8839046604a448c4233962a0d520bec5231ad6377c5d5871507ae1d4431d8b1507a229b45d68917176a2bc45bc8b7d15ea05f45d68d6b0226377c1968df1001a2e4c5db417d9aaa0c046c08d7f02fa1b043638b57155e0c9c48e402b9c5a058c71a8e6d170e39047258b170b9a39841968e571be208cc48b8af103f61bd4015822f176d2476563827292332d9441549178022171c1fc8bb48f0f0f7c5a547798f0e1de46f88e0711fd241e7168e351cda2ec47208e4b162e2c8c730464d8a1a193247fcdfb16c123ee7368b6291f339b458d43f187e23f9247acaab191e2aa2477cbb50afe254a46bcbb311120aa2462cbb512222eb45da8aff118923467278e6484632bfc11848cb899e2c8a462cbb5144e15fc589827b1261069639c81a4918305ac3ce475986261d6240bc7c5102d22f62f78676884729b41488423155517f61d885fd04e5219e439886691772edc17989a691732e045dd482b84e61e4c2ff882a837b2ec44448607037922ce3868abb14b62aaa452ca5f175d226e2f18a2890672b3c5da4759862e20ca15ac75905690aae1558baa912b125446848938b963dd2435cb1514bd02ce2bf845e806302cc018826c87e728c41f948678bd2291242dc27b04e5213e03f87bd163a0852177c1b504e50b8e17182ee909b04a408a813516ca0822420c991132a064a396cbb1107e1cb241ec57512a120de26b88f890672cf45da42d997560f0c30382d890533d4c3f58b4e9037056c00b8b4b09ae246a0c2c61b030a166a21ac3d1086a102a247c577091d1c2e5d7858d0f460e52306cacd0e15116e3c983b10c1a09ca01ec03d176d0816534845a84072ebc1018be1040917063038b650b81205e3de8a790429202e5c38bb28ff3010400182968fef2ec45d781810bfe2d9438a88150fce09cc2a988e115651fd65d88b6509111ac61af8bb88d4b2ebc58a82d48bdb3d4c7b686a306e21ad42f686a4877f0efc3588f7c8fc7147c18983a28ddb2eec37684c08e0f0f4413885350e0d1c964cb82ae8ba72eb439285d28f9b221c28a47cb898606244bb4177839e05da3e0c06117590e8e1af83a2880702f406284028f77178452246bb976a1aec2f947b7855a20f22edc32b0bb51eb645d83011759064e5ef8bba830f064c0c386148f57202c5d847998c5217ac51886ab0f1315fc43a8676813309bc2c9872e811b0264046840285ff0bfc70280df11ba377c6ee8c0d1c0d1e0e5d78bad041e1f32349cbbb17720d7c4d244fb97622da427d4093921e024a2cbc693176906460c88bac81b32e5406c429f853e2ee22b3c5670b2d09ee13d8bac83cb07945db41ab83562eb203ac075177513262648bb28eeb2efc5dd436985120da21a2c0fb0689146e074851a8ee30f5c5368b15016d086611682188dc31b845d9423b932608ea248c49117751bf637e8bba8edf1eb45dc445788ae2ee23aacb871765116e4c7845a8c1f248c5d845e5862e183a269cbb109a6186a2b5c2c90ad511761e1845c8abb0c543e040d59086035218cc31912d90f9e1f3855c8bc7264c2f142c19326179214bc2971ee507561608b9482b3007400c8214803f008c00f8214811307ec0ac81d2806f102c01b81d4806702cc01980888deb1bd45d6474d84fa01022edcab90bb50d265db834717c20d22390cbbb16961d4a275c9f9147613aa38dc3d70e950f661ec874a8e2f026c1bd4463975a2bfc2bf84628dcb0a4c13789f112d61c8a312c625113606321a2cbad068a2bfc372470785ce103214bcf75070e0a5a29fcbab0b2618e429f4037806e213a382cbb706261c1211bc2370472173a382c48312d11b9637288bc8dbf2eac1dc806300e11aee62185ce8a37244c1498978880f0b9420342518a3609442f9469384e614c4562411f823e2eca2a7cbad055a058c2a78c0903991a265d782c905222eb401a829b853619c660481fc8c9b21cc33786710af617a42a9460f91d60cfa304c141176518065d887cb0fa617da2f6cfef1fba24244a385e797223e021bcc4c30cea19bc051885106f1176e6f88baf175a37742df8b4c8b9727f45028bc685a70afc300864485670b4c36882b30b4e3d2a245c6d30915165e2cb8b168b873df41df45c1947e0f1a2cecbaf04e21bbc04a88f286a30c441a8451b8472095455542cf8a3625f416740819c6a2ec4728881680f3020403c837a84231e9c1088bae80d70c5c48884de80bb017403583968b2f0cac32e8dfb16c2294a2c2c57f160e1dd21d1c3ab074516065dd84d707a212f21edc3db04e515e67218bda855f0abc7f241d383a62eb22b9c097095115be518817089c717ac27144e1976e0d046108346843300341b2809b011d08567028e0704322eb42df8baf042a13822b5c3f70d260472052c87309ca027c15888751295023604680a511e5153e4528bac8a970c4c15c40f793e203dc137453d837a1eea28dc7cb12fe0b3a247cbb5160e123a271ca310afe19aa254c16311dd08c62bf853a83572ed4518857f0356231c11841ab8c5e21d439282e90356174a118c2310ba1119e4288a6e882b147c20a446186b62132098c38f026102e616d80b9067d) (ReplayFast.packedGroup 6 0x177e07881208af3177c2bc46e1975a2ed42c8846311de09ca34dca310f95175e2eb8bac8433004c10c4403870e2cea0fec2c5092a2ebc0fe8c0911290a6e5d782c905220a6a173c2e708060dea232c46d0e4e1192343c74b0f8119c605084db0cd308ac4784579888e15e2333c3f70ca31c4c2cd464b882a2eaa323c119020e256231dc6a90ff1168600a800d169615ca2a2cbc917690c8603f84cf0b42157a091c315100624a4190407780ee1514091463590a228641ce40378c5a00da245cb6f081110fe245843e8c5b030420245f1975625ac4484519931e14622edc8d31769100608a8107110e1c540d2417582ea10022e6cbab0b26223415545918afe06222b6ca090961158e5da89f10f0914b64d18bba8a47220c786864689df1914256c1590f8a2c8a250c04300110fb655a828080532ee404d8028869b0df41bd8851039e17c2135c3ed152d09a6447867284cf0c8c2c6879c84cb09a4133826504d621241a64479907e2ec221bc36f132212f21f5cbb5146223ba1d6c67105950cb61f683eb0b8d07562e8846d065906ce06c8ef50ded06c634c869b035d04060808ddf10ea2eca080c10110e62eca080cbb7176a25d45dd84a106be2ee41b68c2b06de07540898d6907720ac446e832b1aaa19a4328866708f22eb45cb8bb301ba198c5c3862709ae06c40818101013a0e6c18b8315100612b413c843707e609bc42c874083630dac1958d55075a0dbc1af82df17720cac6aa855d062a18b46f88dfb09ae2d84702856d036206cc3b78241097205da1d6c3ad077912865d98141094110de4948bad03f620742a78ba5018237c421b44ad92a22ed2250c1d5022635a41dc832b1aaa25d45dd8bb3094207540898d6907720cac6aa8315170e1662250c4a116960c3c5c38598894307541958d5512ea2eec23c8bad05622ea43ba447990ea2eca226c1cf0ba110de6fd821516c10fa65db83b911750eb65a588f087472ebc6f885bf11fd0d2e0408b62866b2be4464844c86632ed4569803e865f21443c8432d87ae05da180c5db0c810bee5da857f10ea10442b789f0853f21bc43c8bc685330a442c881ae852f1d3414b423591263dca103c3e90941065e103815d032d08ce1d582fa833f135c1e8861c81b31a1c7868f188057377c5d6802b1ad2044c5ca859f11f22ecc31d889f16ea067c5d8802b1ad2044c5ca88f9113e03645d9419f9cda2c5c2e6832d1be22eac3148bb1045a22343f287550552050432f8607095a2edc1e1855d066103665d5888d023d016e3878194807339947208e4e805700ac5c38bb2805700e46b58113172a23e444f802b1bbe03646f88bb1065a148c0ac8819120e016a06cc0d9176d036e2f1813081b3377c01c8d6b02262e5447c8bad0c762ecc06c80391ad6044c5ca88f9113e377c5d6802b01b60ee431d80dd0aba2d2c1de830f0a420e5a06dcd55060236046bf86c71762016a06cc22d0282034c6aa83011b0235fc26786c7120d034e1dc80dd0ef1016e5d98715110e21cc58a87510fca1ea4318862f09562d942394039976e00e45cb88f9113e0cac6aa863b175e2eb440580dd077215745a580150a421de2028c1cf0ba900e63f28736805f0cac196402b976e39b458b8bb300a2021c0158ddf175a1f941168bb11c82036c1dc8803005e08b4028808701b6200c1dc8bb118262ecc6ef88dd175a1f9415680dd176a067c01c8b95172e044c3748d6b02821e5c50883a30ef21084507865f0cc6040c5dc8df105be181c6fd8b611c0a1fc440c856d036214b4421823e807301445d680db01ba0ee41168e6d162e021c01588f900722eb40cf8bb501ba08b40438803077239045d88bb31bbe23743f28141142227641d187790842166450783ad1be20ef46fd805b053e0cb408986e91ad638b43cb8e350cc6392c16f8e611cae39642b1844f053211e40018437067d00e65d785210ef100be6aa832b172a167c47c889f033e221c4ba81410c6a00bc1448233077a036417b8ae505e60f9c53783091c9617342778e61065a395c72c8df1046a018c246834b065e0cd43ab80d300721bd231acd550656227c6ef859f045a021c40183b9175a137c1cd8a0f072e21441de819b1be22ed4196829e886f0bc4551429f9772148c2e68e050fe220640d98177053d036e5c38bb280a308ac116805110062eda028cbb7175a01443168bb304560cac6aa8b87028203741dc864a80a3377c5d68b9511f2227c0288df1065a1b846b584370f0e036c18a8bb681b7036c44b86348f0f2e545d988f9113e377c0288df1065a148c40c8159120e2ec431d8b4b176e0c3c2908887077a0d7417b46e1972a23e444f8ddf00a237c41968523176620640ac89070ea21f94370463b801e005c5a540518c7601440738b4b00da005c45d8803176d014631d8b95176623e444f87511bbe2eb43f2822b045a1e1c5da8d5512320ef41af836f176e2ee440180511462245c4838111022a157c18087371ad524661168b87028208ac1cb8803176d245e5dc8ddf175a1b842f787491ad60b7c5b9478782822e1c1158bb70ef3200c2ae864a8c770ee45db44b780c60ee421543599bbe23745ca87790dd1022e1af84cc80571e1c006808b175a00ac5d78b9711f2227c0898d69065635541ac8803176d08ce2e3873116e900ae01587e50e6d05f6107879c8057))))) (q (q (q (ReplayFast.packedGroup 6 0x200c43483bd1696151c24540718ea2221c3f48a0b020e2c541cb833f141e0ef40fb81ed018600fc57f840110ea2bdc2c681cb00e2122a093cb650ac902260848b650aca2ed4084817717022eec0df836f04ea0d7c5dc8887162a1c54489836b16ca2de45be80890b1204dc0938ad908e5049e3bf82cf1696049c5b281e90442256412f8257178e0edc1d74127824e11e40ed8287055a2872093c12711c2091a093c58916ca1c54139818481131d445da8b150212244c5c08bbb037e0d7c5dc8275077a05dc38a88870f3a06bc0e8813b024e10040b587b5175a1dfc0cc8088824f2e045dd8bb5021205dc5c381bf06d609d41de8751162a244c1b7835f177207d438a88870f3a07a40e8813b10ba06bc4ad81f902f203741b680e901da2d945bc8b7d12b2049c16787930efe2b6411e412783d2256c5da88870ea2096c5a581e9124e1c7c0b481f1024e060212dcbad15fe01843bf85d31242095c0ee86cf0b621c02123c25511e907463a88887162a1c540d7879d122603a4076895b0e461cbc5d6804b0332083c15482b103a107e648980e901da1c5458a88870ea2149c31c80990b26012c2bb879d175a083c57281570332075a0facb650e2a221c5d5874b0c72161c2c982ab0f3a063c0f48208837f2ed44898751037e05dc13a8b8717022eec0a083b90b320c3c5a58751110e2c5438a817902822e1c0bb80dd0f220ee4084888703021cdc1fb81411702037413a8bbb024a03c426b86a6837f2eac2c9897882f3019c40d4177976a244c16e8bab07721d444ad80ed05d21cac03383b30aea09d40848b650e2a221c5c08bbb02f20db41b7836b06be0ef45a58bb914620ca426b892902b606fc438861905622eb4406824701460b7c0c28176837f2d9438a8b15176a221c3a88181030a11cc1fb8ad9023a2184139881308c607c438f4179976a244c16e8bab07721d441d98715162a221c5c08bbb028205e45da8575122609d45a5818508e60c3c5368ad9141221842e88273039e1dac17a88f482f3135c4a2847282ef1cb4139410996ca1c5458a895b176a221c5c38b8117761d440a087e50fa61f843ef886510b224944f883b304ea06fc4ad89250fc22ed43ef89f10ea225e45da87510fc21f7c4f8895b124a219458a871516ca05dc5c38b8117760d7c5dc85a71e923d7c4ad892504ea0ef41b78bb50ea21f843ef89f110ca0ecc3e988591cda1f947868b650e2a2c547ea88871f0e408c0a08a6d14b62ba456c8bbd1f8a3fdc26b897900ce164c09b877f02f23bd471686791ad61de406f867b08ea1e043fc80811c6a2d8c37b89ff09ba1a741b8879b1212251c7bf8f6b0d8610cc0848f1516463bfc4b28e4b1c8105e6309853b0e3e05a40fa81f106820ffc1d2840d039e28c42e84177847a2a9c5578b8117760d7c5dc8275077a0dbc3e988590fca221c5bc8b7d026e05dc309835503f2096c4fa85ff0c8e1a6c0bc86150bf2098c110884309d22f1c2a8822904ae158c48241bf87260b742ba87751756039419784d7031219b44a280a3047a2abc047827307ee06fa1c9c275176a27c45dd84d7097a1dd43b88573175905de2c98bab00ce23ac1af8bb904ea0ef41b68b15176a1c1405b8af1175a07ec494871f02ee05a40fa81f113c60d065d583b911d60cdc1a0839300e21182449c26f0526267a2f9ca83150e17ca375c6eb17712246428839a911f3c042b4488388da295a407c88912e1188e23f8a070fd518664078bb28537185c307829b0c31005e5d58d690c46005a437c9a9176918463088bb6894f183425342b78c5221bc15b436781c20d9a1d1c32b0746377a3fccdf10ff1209e40b8b2e8faf10cc306cf0d1e290a5614a8c1f068103ae77a87d70d86199407545bd975e223439c85bc87d32eac0738936802f2cd4453859e802b2edc00b801510060fa22c1c583176905e60bc818b08850e96554860d104d0cae1958b61074a261401743ad875a2eba151c2a31ecd00f65d58bb7175e1b7c01e487d97421f2c26546eb87561baa43ccbab1ad222fc2c5483f96c21fbc089482f965e1fbc320481b80c606ba247c48f1769203e43a85148cc327cc33088e88ab32ebc3a7880e8a7310b419f425385d221d42ac424f849e094c2e74311976e0c4429c826c903300bc59744cb9c822cba1d3c3a70995202e725811a8227044c5b083a5130a1b723fcc7791bf60e941d18ddf0db917665dc815f91a62d1c2ec815e8deb1bd46b5434b8cf20d2a18fc779063d10ce7988432888b3cc422244a79e62129a06cc87d01b11fc643e8f1a8def1bdc06c47d78dee3c6a1e9ce6307a51f2e7318b1685ff0bfc71c47c185fe38ea005c2ff0015037e06f8e388f5b037c71d465d81be002a31fc7ad0c7d19063d686408b3f1eb471b432b8656167a14cc32b0cb9044e089859e81e72ebc07680fb01e62c541e5426784ce2eaa01dc82f007502664b5809883fb2c540fe426b834209aa0b9c173053112de25b8baa8f0f2e1c5d9419f833e2eea1f9c3f317690b661dc82d88f0b2e045dd41538332054a19ac33517690996362826486b30d645cb451b801e206a102c90f040913e6077851a868b03cc1a2423b8fae08ea1a5c67b069613e23bcc1130cb91d365d88e410b5223423a5c60716ca26fa3a0c30d07351c9e5d986f59112047a0a9c17302a51ba64d589af0775) (q (ReplayFast.packedGroup 6 0x2de45be8f0d09aa24a41c484c5176239043a68b6710fe2d8c0d989ff018a2c4410283750b8a0ca411d840d0d1200d406d84ab066e143c51488f515aa2b8458482511592142c13940c5977613547e28bab08ce3f5477a88391aaa408c7868bb71be63d2c26e812714122eac439857f079216441f78269014617842b181e104b2073c12686cd06f605941398139027a031414e41279bbe00ac77f81dd1e2a3dac3518371024e046443382cd179e099a093c4ed03da251c0934087970e03746aa80e701ca2edc7368f8710c631b45bc8b7d02822e048118bbb1e1a2ed47af878d1be6002c1a187791bf620fc3e0867b059221cc0338bad1bba118c16e857f15fe1cfc36e83811f8a052429d8bb91e96243426a8929008208341af838916c613140a38ef5067606cc4ff871109ba077434e8f6b06e23dfc4a389090f363f542468015085e0b2c04385c680bb2edc5c38bab0772218c0a08b8117762ed43c682c900ce15ac09081331cda1e346f9800b06861de46fd883f0f8219ec5c38bb7176a2e045dd814110c62eac1dc80670ad60b24090811d16fa31b4084805d1dea11d418b88390dbe3e1c5bc8f0d1ebe21cc1af89f7065e2ec43a6825b04ca2d945b187eb09da04340d989ff09320104139869d11de377c36e8b350e223bfc78a8b4f088a3dac7bf89470706049c57c8759119e125435d8247053504ce5dc85ef146202240c685ab09b22ec45b2810d076207e407e8133073a116c1b782de83f321fc5dc8a3104ca1cfc2e282730f061b2c521828103f1049e8118fc512121e6c7ea848d099a10bc1d6405d80ba10841cb84df0736283c1b58bb901fa1dcc5ee8329086504261648067176e2eac1dc812110e62eb42bf8aff029214ec106862509160c5c23982dd068a2eb45db873f17560ee406e846307ea2ebc0c681090b561f4c0934109975a21d42318a310e8a2bfc03183eb04f609cc3cc85eb0f1204cc084812088e72ee41af89f708e5122e26f839b177203f439f4473865e1b82233c23d134d0b365a78b270dae0b32219cbb90bde21cc09882790a1e0ef4182858300b110a677f8fdd053e1f1a1d2c35d0749103e47a829103f90ede3fe81dc87671ef42af43af9dfe0a7a1d2c4670cd90e4e52786ce87032cd4427859e829305240a2853a86ab2cd45d043439ad61a5c6b44341858204c217cc27d0c210b9e03f861085bb2eb437883f4859b157c15f42bb89da2f3c43342af97022eea140c97f15ea2c2455f8280853f1fc43eb41479fca3f9c15d814715922122143c28905d218d44ab42679e9617b20a3c2af09da17a435f87888113051c0a2808884cb1b0443342638de2161212dc1470e75094e230807c848f222c167423d885210c41d642179702408a105c2e7177107e6445887f127107de07680ef04a5005e3fc8df1175e35a46aa88bf0b16005a0facbaf0f46168a0f6cf7f0bce0e1c41441df932e13b436282ae83bb22dc21941d39c5a21f20e8c0a111c506fe1c0890306f6028c42888730cd9069677a85690cca10cc2f6417790e61eea0b4c20b00ae01f209dc74d1c5a0202093c4a503b9048e5d683eb10b5042616482a8811321cc45e407197760e5c37d8b4503250146084808900a201c2061ca0f081d01c603884ab09e901c64438b150e2a2d94239405182822e045be8b870212049c5b28715162a221c5dd8b790ea204440b4805100e20e2c5dc81770ea2221c58a871516fa2de4044814117022e1c5da8109024e030c0bc83b900a22eec038838b177205a43f48b6512b616340a28123154e23ac382813b0bca07dc25b83f7030105de3ce8221029e05543d98123155e098c1c58bb9162a2ed42a881bf06862a9c4ee818082771d4458a8179077202dc57881fb030213d41fb8729023a059c0f381df03a5048e5738ad90efd030e38a8b15110e1d445d586070b1a099c3ce8a3b044205543d985b9178e18dc13184ab13c101c6443828901ba2eac303858d0b7205543ce4051811204245da8b8717022eec5bc8b7d02820144038832f14621ac2038c14117022df45bc8b8702120224028813b176a15ec3a88887162a1c540b48107024e2d944ad8bbb0a8a073c0df8aa7155e23ac09180670b1a051c0388bb50af61d64286842105b2137c1a38bb91316234c2a24071975605dc317885d05d21ca4335827902ce1fec06180710a5105de5da857b0ea2221c58a871502d215140e7810704d219bc33982b10146135c40f8241045608b4061895f00e22ee2091c14116fa2e1c5da81090112049c38a8751110e2c543ce822116ca05a42bd81bf155e098c09d8b79024605dc3ac852882471c540838115162a221c0d28bad0ea21e743d9815502822e045be8b87176a04240448127044215ec0b48545039e04ec001811112b62eec5bc826302ee2ee417c835f09aa137c03588d911b616d443485010d922b640918ad104ee2bbc394807901a202943fd866a80a32ed4443812716ca1c5458a895b05120aa410b8051095613d2028caa7155e098c16682890db6039c07283b905522ed42bd8bbb1252060427a89dd13a609bc1328279053e171c40183bd15ea0bd45048050837f2b9c56c85b482ef1ecc0aa8751110e2c5438a816902222d944ad85e3068628a44ee818082d3052c460413b910e0ee416c8bab18ae1b6a061c545039e135c18b830f062a) (ReplayFast.packedGroup 6 0x2eb201dc03b17022eea01dcbb10fa6025c3038889029200ec14480ca807714845d88bb70fa6181c44485f716ca03345be82c1176a08141a089f1052625ac2c38b890076238446689950db20cbc51d888116f2180204bcbb5176205241a78bb702be2eb42ae8097077a09e40a340979762057c5db8bad16ca2e041a787d317560ee42cc830f01ba1e442ae828500c62ec4156816309ae01c45a589290976025c047824b07ee20d4067829b08f6124c1d3415f869e2ec40a483c9028d04365d88b650219051e0a384f901b505265db8b81069e2ee40af838b0fca037414481491756215c5d88607019505260a48bb081233dcc7ba8041140a0242166c31f16c10a765ec839e850f296c5798b09167d047e6ef8b970226221c08f8d6a85031bd436e415f8716038c0af426990a2123a133cbb11c8216a440541df8e4a1afc0ef42138af6084a131c6330e8a231212dc7430de509664138644849b0fdc30041bf8f7a1f140df4247962a0c9a122c60d088908ee6c086c71afd06967208bb1164e2d3c16682bf0232069210bc5e10749084e3638268841b135c47640239cb211e472b40218046008430841f9820e04444374135825204d443741ed8032006c30841bf93620852093cef50d0215a4222410d824e15ac08641a580fe1faa01cc7ad007223ea0a2c14b028a17520cec94720462bea0bbcb0915e60fb20b2c80f1755057e1c480e1071505263e98368828f05240a38bb1176a1f4c318862f095600d406d82050e26224c3ff84d2829305243e98bb0829300d443982a8828f051c07583d117720a24319862917560d7c5c08bb7077201c20a3c03517621f4c43982a881d7051c5d8862f0c6212ac3e9803501d603ec389889317621f4c3ff84d281d7051c5da80eb176218c406d4147806a2ec43e98146823b06141394109821231e408e413d944e0cba075c14101d504e62918f52826737ec41f40eb81d618bc3ed803510e60aa2093cbb116ca1f42075ca4901d61f4c5d840eb97722e1c09383df176e0f8401e8d55053219740758bb507ae0b7441c8af91fee0d7c7868f871ebe3d2c01a88731762390404985a9056a2d9459e813d0cfa1f443bd8b15183e21bc6f98ef51bf62d843e0874d09ce1a3426e8b81204639b426482a9023e2d8c46482890c6a0a1c6b589ff0ed2377c36e86c300822cd47b5869f0e2220ec09c41279772057c0b28bb906be3c345db80eb170e3e1c7af8f4b176a00d40a48ff7024e05dc57c88391762390414486290c62085c5c0835d0b520ad45b2838b065e35ac1378a3d062e1d64099877b1aaa04243bc895712b600ac77a835910de010432e8ddf1be639b477f87c1007223ec33e84750fe21f5c78a81b309323dac34f813882ef00d443982a882cb2e045dd415f8fca1f7451e4149806a21cc0a440eb81d61f4c5d840eb90e600d45dc80eb176e05262a582a8828f21cc15440eb8f0a00d45d880eb01da03ec535871311261ffc26940eb97720d7c5db803517622d943e8877b10de16a47208f0d170e049c41c8ff71f8a3e1c7af8f4b176a3f5409e8c1f1dea05241448629042e0ba431a838b1ad6256c6aa87791be619746fd867d16c21eb43a684e70d1a13747368b6313fe1b0c7b586a306e2051c08a8003029615ec2af85631bbe0afc2b38f0108fe069420180ea829321cc15441479faa0104276890a827b21cc15c82a8824f2ed401a8873175a0d142318aff0e8a05245c08bbb17622d943bd8273176e0d7c43984c90552230c144832f03c104760a5894c8213052c56240c58626147c38d403590be00d2044c1cf0a8901965d583b91006039403240879e961b0a032c065023901761898686806b00d44448bb0807b1cc41c54035970e218c6368b7d02822e045dd8bb7176a1e341648bab077200d41898aed15b601740ce803d01ca039c1ec405d976e0c4c5d583b90f1a21cc5d681090292018406e8bb906be28243704035976e2e1c5d583b91cda3e1c4318b7916fa05045c090231e1a2ed47af878d1be6002c1a187791bf620fc3e0867b0592019c7fb805d01ba03946aa8087107202245d58ff700ba039c0728bb702822e0401a880317760d7c49486fa806b2ed45c38bab1fee017406e806705921e340438bb70772119c1a18f5f17020394073887310c62eec1af81411412096c0c685ab094600d45d882b5027a3c3477a8e6d1be61de46fd883f0f821d345b189ff001619ec23a81b310fe39042928a4f0b5e140c41c8c6d16f22df426a8389028e049c28680c4824f010415a8b6517763bd46aa8ff71f0e408c7868f5f1e96057c52d8bbb06be2edc5d583b9141221cc2bf8263066a0fbc13485e10ac60784349854d04b2097c0e784950d9e2f1c0df8337024d057e26e8ddf00561a7477f81dd1e2a3dac09c414794b60ee450488730cde05dc09b854d04de07f40008083045d02265dc8f491462169c044815f0e7e17140c68fc51bbe084c5e785ab0dba189426c8b35027a243413c850f16c6200c1d8833b0366119c0fc84dd1faa35fc34e856706e21ff40ee8244827b0ca406d40c596ca296c38688b3018a278209ccf5f00820b34515413397622d9408688b30c0a141a093ca0513d5031624a8336806b2e1c5dd835f02822edc5d583b9141229bc16484671cda37cc00587791bf620fc3e0867b1dea11d47c3886318da))) (q (q (ReplayFast.packedGroup 6 0x438786e286032ec43148bad10ea28e42b342f98fca12020eacbb5175e046c5d9862717621c544ad8b65032906d67808681075e122a08dcac117720be40688bbb1766075456081b517622ebc5d9888705f221d439c8e6d1e92355414c8e2d01be0e8c04083431ad62eac720811b06763bd437b84dd1c6a392c21e80d1176e11f42df8bbb07ae135c5dc8fc51be23e1c1898f5f0b4e1a741b8839f06da0dac2328ddd06020b4c3e58f010d020ebc7a987c91ece251c35983891f920e74423842f1fd61b54368864f000e3c321cfc6ed06ba0d8a14fc4af098e2aa20dacbb3170e06d20eacbb50afe289443a826312222bfc0ea41b59aaa0a6471680df074602047368b6306960be45d78fd50b7e35ac5d58ac11e922ee47e28e351be23e1c0da8ddd005e21f406c84dd176239041698f011ebe0a7c2d3869d0f920dc44a38a370d723bd43408f531ece1acc7e48fd9108e10bc786839f000e28ba0dac0d105f22ecc5d7873915822ee458a8bb1110e1c54309876717621c544438bbb162a285443a8b65036a256c42585ff030a18543ef818f05d2130a17cc0d115822edc5d682f91776285423683d7062622ac4eb841b06110be617c8b8717650be67a48e6d175e377c5d68fd515822eec06883d71106073c50a80c117562ecc3a88d6b17723f147c38b15176a3bd451885a71762221c38a85e316ca1f9c0da8b1f1ebe39042b4884109b20be2173c2e70d010be66aa82991c5a037c1d18081068637c40178e35174214a419d86f709ba1a741b886b51e1a27fc43e81dd05a60be400387c91ea6194c32789470d661b4451b8fc90daa0e7c7f7843e889b0b4c00342e7969e0b9c2bc40079c5a355423f8007026a09f43548b7685f33bfc7868f1505f10b4613e81350abd097612e87ea81a303445d940439faa3dcc1c385a71002010a068cbb10aca2edc5d780d1089a2e1c5d788870ea22c5438a8b650fd212945dd835f175e1d4426b87e5045a08ac409818512be200c11782730a160f7c17282d1036a10345d644a58dfa0142226cbab089a1bf43f28736889b01445d740d197622ebc4438bb901a22eac31486db0acd097608c855e81a32edc1dc8bb117722ebc4438751162a1c540bc8573175e1d445d888870fd22c542f18bb5146215945dd84d7176e0f442b3844d07a208145d78751110e1fa43d78b650e2a2c542f18a3109ae1f94116822b102a0614401827312660ec445488cd15d614ac40e8a93167e244c12e82b70b561294068857f098d11360cf841b084e10b440e833f062e2cfc2a884ab081a15d4226457397622ebc0288bb68ad31fa45b28baf0e2a2c5451887e5102a06143fa827312662b6457384ab119a23d42ba82551279159e3038baf110e1d4458a871516ca1f3c3098615032a07a41d885188a73109c29c40079c5a11fc01081ed0c222a8c00341dd8d86077401081ed15462592293c28b0d290c066f88527175d0be67168d55169e079409a83010abe01fc17c400780fe001a2b2cb81176512766aa88788797019c1e54433976a21d4518856f119a127453581e088073f145dc8f49076e3d4c1b38f6706e20da44a38403146e1acc35c8f731eea0e1c1a08a13086600221e9c8b5094d0b4e7168d55005e2cbc169423b95be09ca08dce2d1aaa0e8c71a8e4b0532037c040811b07a608ec180411d902604722a8cbb514622eb443a8aff016e06ac37045478f560562294c4cb07a5149e5d68ddd0b7e206226cc76f09d908ee11d88ca85a70b4c08a84d8852f133c11d82968a47157c320450b851221d41188bb08a0f2ec45d788870ea22ba4244450390fa25942c584cf15451406011863a89b338b432288cb0af11336020819c87470a641d144c5976a2bfc37444bb975a21ec04b43ed928e28dc1c0c69f0d660dc47e486b91fb23fc41c042a39fee0fb20accfc5033a1f242ab894702b207b42018b2f169e0a8a22dc67f06e6116a250c73d124110fe2c7843f09411116222832a89473fdc2b0449393321702247c4d5173510be2c78327864e10ba151c64505461aca245c7c91ea6251c7b3848a87b30d0435983d889171acc201447b8c8a11ce77a8bb50d023d4c7b38369128e0e0c35a834100120c7c2b08fef16e21acc2e18f75070e188c32743d996e20f62201cfc50805119e24688b080772e1c01d445b9f8a0d9c32783710b86100a222c7ef11fd010e7e28f6706d2251c0218a371f921ae435983411eea00245038433863e187c48a438186820e02217c31f001107e67b381f916510b3608987ef059910861d78eff06ce3c541b886b50682002418f85611fde28dc4a387c906b23dd47b38a071051100e7e48042833b1a743e4837103390fb61a083d99fde0e060048561063d010e7e28381108e158418f800900860f2635c8389087a3f521d3cfc907010e7e3698fec867b0cf435b439d867a3f7a1c4c9090d6d0e064848fde86d33db47c043679ed61a821accf6b1f010d5e32e867c8687197433d400b801619ea1a0d0230ca90c9e811865a863f408c32b42dd81461722160c851069e285c1ce42b78956224a140c357177509ae4f786608027004c1b3425b85022eca118c7cd1765022e0458bba821304245da41d183a22ee208fc11f1765057e318825a802f005c5d54149856e2eca065c0cb0c7d051e115826a81970cac2cf40978462) (ReplayFast.packedGroup 6 0x3f140558a2d012206741f8872506f102ae43a86291f8a12c41da81df0999027e5da890f07e502365c08bb281133c343e5883b03c901ce7168d6b022638d47258bab1aaa027c4b287cb000a2a8c2678640809f2eec07280e716961dd2021c073177614845d98bb701a239b45c38f87009e2eb46ef8839018a010c2d38f0d1dea355414c8e2d01be35ac089808116c627fc21f8475036638d47fb8bb300e62eac7ea8bb71f8a2ec472080511be600bc1d182d310fa2c9c780812707a63d5433f8947146e0e047af8f6680f33c547ea8f0d176e3f140ce84031fca3f9c5a7844b073d010e7168d6b1bbe044c71a8bb701a201cc5dd8bad018a3fdc41c8f871dea2ed45d98d551e962ec47af80511be600bc43e8fc51aaa0a64716843f08ea037c6b5811301022d8c0d984dd1e1a0edc1b383711dfe3c547208bb100e62edc1d181a51eaa194c021845a809f2ecc5c38f8718da2df45bc80d1176e01cc5dd8e6d1dea2ed429088750afe2bfc03c80610b4e28c40b882051fee02347a4804f062e0c3c18a83eb0efe2d2c04488630c620a241748865095609e41858bb110060ef45b28713030a166c13983f70bea0542044c0730afe03446b58fd51f8a35542c8866f0e6a077c139827d004639047af8158809f02ac0b18bb500f208145188bb310ea15fc0b88aff18da01cc5dd8521176e2eac1dc84d701a2018c02788630c620a24174886506ba12ac13c836d06d60c2c1de8bdd00b2072c0e3806f176202245b28713092a2b840c282db07d6165a044c4ab176a2ec45b28713030a28a44f088eb11ee0d1c20485310111013e055808d1e922edc0688bb300f201847fb8bb51462169c57f857f10ea2e1c7c38b7d16f201cc5dd8e6d1dea14846b58fd51f8a35542c8866f03be05a443a8bb5146215fc33680a302c605c45c38bbb0a422eac1dc84d701a2018c570891315ce27c413c804f04f221d45da8a310afe19bc2c8820502e22bfc5dd80e501ce171c49483bd17622d9449287131452078c21982f504e6073c0a6404f872e0db41b583bd17ba016402781cb038e203403784b91762102c389810e82d30fac3bf873504e609f40118f5f1c82056614c8e2d087e11d478680df11a22d8c0d989ff09ba067436181dd0c22392c03f8123859a38d2087caef13c102ae5da8079040a28c45d988750afe05c457f8c6d08c602ac43182e910ca06b4087831709a613fc091410f976a2bfc5d988750afe01e41028c6d146205c423180ab05d206b40d5828901a22edc5d58073177639b46ee8097011a2e1c7c38b7d16f214841dc8a0f1ebe043c24a8ae1066e048c1ff8bb0821f3d246aa82991c5a10fc77a847501be35ac089808116c606cc26e8f0d13fe38d45db80d1176601847fb85a7176a2bfc2bf887500e63f547e2843313c2157c19c80cb03ba06747f281df089611242718817109621f46f982e7080502ae5da809714622bfc2bf85910d361134091408d976a01e45188aff0afe2ecc43a8073177614845d58bb7011a0c5c18783150ba21c845a589bd07c224a43ea81f70f42171c1b08bb101b6218c4328666811b2eec1af8bb5040a28c443a857f02e22bfc5c3852107720e841f784df06ea26f407280e70ba20eec4948ae10c062ec417a849a80f32ed457f857f176631b45c380d1176e2eac0398bbb0a420ee426b806317720d7c0ac8163018a01e418b830f062a1c845a58a6d07c21dc44948b3f0b8e02ac1b08053092a0b041218a4d0b6a17440e481c1038e06e40e7820b011a07fc2ce8461021e05a203cc16317762ee41af857f10ea0ee426b80d100c60d7450483ef09be164405180e501ce1dd44948bb10fca2d2c1b18b6504620b9417a8407059210140dd81c3039207fc101823f092a0a4403c896111ee23d20acc07317760d7c5d9887518da2edc5d58e6d0a4235ac71684a506260c3c18a8ff70e420f842e38bb11c823d7c0ac44a5976a21d4636809708c62eec1af8aff0afe14841dc835d1412164433781550dc209cc5d88ae115ce131c2578bd0889b131c5708ae713e206b44f0406b976a0fd45d680970ec214841af806b058209ec3704159976e0ee41608d550532037c6ee8113069602045b181b3175a2eec7ea8f0d1f8a2ed477a857f15fe2c4c1fc877113fe218413d8df30abe027c2278273008200bc32083d31dfe164434e86451e2a28840938f8706e205621b2ce2d089908665dd836504321dd2226cba10a51027e0898e351aaa392c4b287cb0046148a039cb81176501be472812500e601bc11f407b977201ec04f82e506fe2d2c2a140d181a205045d9443f81be0d0a217c06701710fb630f84ed12360ac41da43cf9ad638b477a8eff1e2a049c122863d05ce2d3c6c08d7f04fa1b0443742d18cca2d3c17382d10c790e8e6b5844d17550e7e566845085cf3bd477f8f1505cd0cee7b380430cfe0fb20eac1cf014626f41bd411b8a6e09cc0c5867281a3046c0688bb7175e075419d8bb31762221c5dd83cf08fa152c18986fd04fe1f94116861908ca2eb219dcb8117650756068811b03aa0cea1c4cfd51f8a09141b3819d06e2010a19dcbbb17662ebc1af84d109e21f945b38b150a0d0c061dc85c709bd07565c08bb282372b040ea8baf023603445db8bb917660c042368bb117760f5c26b85e3062622ac0d189d70dda227403a82f9176a)) (q (ReplayFast.packedGroup 6 0x19b42c881550aa609cc370841f119e12bc48989f102ea14ac0b6885480f737745d6807b169e37cc170886e819b3d9c33f80c081970d9c23940c1928e1a7c1c186b507b1007e6ee8bad1dea2ed42d6847f003e1ef422840b39c5a3774720864117622eb4277863c815f2e045d9409b976a0fe4197874680ff35546b4849d105d01ce6aa80cb00fe38b46aa8ddd065638d45d6887d00e604a40df40739c5a35546ee832b1c6a2eb406583b310f901362388405081603042208270804f162c0118b1c804b00945d9815901a22edc013809b17760f440398b87040e0d3c08780150772171c038836d077a200c5ee804d1776135c5d98bb707a22ed41a78bb1170e081c2468063002a0ee42e3807106da0ef44018275134e01642c180af014a02cc3f280cd01b5043e04d8bbb176603445db802700e62ed41a7802502b2081c518848d032e2ecc5da8bb10c0e22243148bbb07a2135c5db806700be0c342fd85b9077a01d42c0889d05e60c3c1f387e5021e06f41a481cf0cb205ba0cbc19704ea02aa0cbcbb10c0e2eec1e884d7176e0ef403a8581113a0bcc18787e509020cfc1e18aa512cd02ae5d882050156036a0b7c5310a8902ce0b18bbb07a2135c25f891b082e02ca052c535014a09c20accbb701362eec06880731766009c1e88207175600542e383b9004a018c0b184d7091a0d3c5c3807106da0ef45ee880304ea013402c89a70172160c057827100de1074059c1c5081502be5d885e3176a12340b7843b032e22c42ca881d013e02365d8826f124a1c3c2694073804a2ed45188bad0afe2bfc04f8bb100e62ecc5d68745176a0fd443a8629011a02cc4448307122606a2039c5a71f8a2ecc5db80d1004a2eb4030887504c63e1c6aa82991c5a10fc77a8e6d08ea037c6ee832b01022d8c0d98f0d13fe026c720807307a63bfc04582450d3e0dc47fb8bbb069e05647a48f5f0915022e7868ef500e63bfc78a8d6b1c5a35540f2808b00fe1902052c3250819026e5c08bb2811738b46aa832b1c6a392c77a8bb5176e02245a78641026a0972012c0d1176e022c02b8bb909ca009c24680a517760f4413f81ad175a058c103802503362f745a58281013612fc28b851d139202bc0db8425086a105c1a98294804b03440458019003a06b45d686ef02c6009c5dc8bb704fe02945dd83d1069e06ac39082b1004a075a0d6c0a517722ecc43a81ab804e2eec5d98bb1069e056437e86290fca235a052cb811765022e0d58bb9004e2edc0688bb3035a029404581bb004d02960688027177206ac5d981ad1776139429a81bb0e0e05bc0cb8bb11112181c0a081c281172ee45d8888917760d7c13f83d10c5212341a78c6d0e421604045805f0fca0d8c5b38607014a0a8414d41c397760d7c2c0808b0fca0e420ddcbbb0c522eb443a835f176222243a2846906c616020d6cb81176506ae0d58bbb17022eca0d5c159177106460b383dc82d32eb443a826282b3009c5d580d10a4205645c08bb282b32ecc5c383d1176e00541dc835f0e42039c0384149976e00541af8313045d032e7168ddd065638d45d680cb0672052208dc3b50ebe0ac408d414992ca23540a441279f8a0d9c1b88fd5024d0526716887d12ca1eac0df411b81462032055c925019902365d688750c522ed41da86e080f72d3c3408021026a205c31e40439dea2ed47868bb71c5a1b447b98f75070e0e1450382150fd6140415940079ad23c342378006804f2ed403d8a31176631b45be8b79008618a404687e5021e03340a48bb110ae036c5b28607122615d42c381bd0c2e046c27588e1004e2284430408d82b2377c5db8bb31aaa2ec4720808d005e01446f9408d9c5a35540ac8ddf065638d47258f5f1e1a3bd4736829901be02045b189ff087e11d40d9807b0b4e2ed45188bb7011a2eec06880ab17662e1c0628ff71f0e20e40b180430c52148426b8fd51f8a21f45978eff07a6022478a869d048a0e241b883ed020e151a0acc07b176a28c45d980430afe21d4258845f0ade2ec45d98875176a0814518862916ca181c46b87df124a1b940f084c50d0626e44f3407b9e962edc0468bbb01a202ac5d98b87018a3e1c41c8d551cda010c314852100f6043c43a8ddf1ebe056203dc08d1776148405580d1176e2ecc5c38f4b018a3e1c41c8d551cda01ec6ef8f5f02b30a64716843f1dea11d406f832b01022d8c0d984dd1e1a27fc71a8ff71faa2edc7e28bb11c8201447258df303ba00bc1b38b2f06e20224093cf53067501ee7af8bb310ea2ed42bf8bb7011a2eec06880ab170e031429084d717720d7c4a28a3d1e9631b45be8b791fee3e1c41c81631aaa0a64716843f1dea39b423a80430c523f547868fc501be2ec472088d700a21f7c3f08df313e223fc3158e350102392c5b181b313fe13740ee812709620b642b6867506f228b4428831501460fc42d2807b06fe259421041279f8a1abc0ef8235033902ae0218bb30c522ed45d6857f10ea02ac518856f14721b846368aff15c227c40c881ad086502ae0218bb30c522eb443a810f1aaa0a64716843f1dea39b423a80df1bba0cac0408b6303663d2c26e8bb91e1a27fc71a8bb3175a21d40468bbb0a42135c5da80431faa2e1c5bc8b7d18da118c7c3809709a228f41af8ff71ebe02ac0ee8e4b1c81043e3f288d7176102ae43a857f0c52) (ReplayFast.packedGroup 6 0x4d4725855f0245005e012802717662eac00b8bb900532ed402789130155005e0128bb3004e2eac0188317009e39b41af80af00620c5477a8d55053238b421f80df003e009c00b890d09ce00945d98bab016620e43ac8b151be612741b286f7176a0c4c78689ff03a60f4c7ea84f31ebe3fdc5c38f87117e390403f848f0ea60fec3148f4b0052008c428811a809f2ed457c80848063014c7c3802517662ed40278f0d1fee007c0578027175602cc41c849116ce0d7c77a8d55053238b421f80df002e24342738629117e296c57c84f31faa01446f9849d06ca1bdc4ff8f5f00623d7c5d9804f003e009c05780b300a2014c7c38ff717562ed4489890f124a3bd47868e2d002e355414c80df121a20e46f9849d06ca27fc21f84e70dee2e844448629117e35a401284f31faa3904055807f1e96137473682a903a602240ee88751dfe02441b38ddf1ee6111c2394031967e12540188ef51aaa0a64716843f01be007c0138017121a139c0128bb3015e2eac0598839176a013c0288df3093a0d9437b8f0d13fe014c444862900ce39b40e983d31dfe015c15586ad164613e402f8f5f17423e1c7fb875306be136c45f84f31faa3904055807f1e9619140ee80cb07f61c5c24740319c8201fc03983c302ca39b40e983d30062008a039cef51e1a355414c8e2d01be243424e836513fe10fc27386f717423e1c5d588890c5200942798fd5176a282419f80731cda23ac0e9808911663bfc1e9824500821f240608f671ea63d547a58111000d008e7168ba11e1a3bd40e9808903ba3bfc7a983671ece0da406080231ee502467208bab111218a401284f31dea2ed44878913124a02ac1548f4b10ea3d4c6ef867f000e0562029cb871765013e5d9801f018a02ca018c0851e95009e7af8025176602bc0138091003e00c45dc804f1e1a3bd47168d55021e377c1958e35107239b40288df3005e074c77f8f151e920a6406f808116c60ebc7fb8b871f0e169c21f84750dee13742798fd50f9203047b38f5303ca2cbc720404f976a08143038b650626120c19b89670d3213e4571889a806302bc3a9835f004e00945da8af91766007c08483170eb200c409e80851aaa0a64716843f1dea007c0488e6d08ea037c5da8025176602bc04d80cd00a237cc222808116c61bdc7a584dd004e04247af8f0d13fe38d47208e4b03ba0d9c18783151fee3e1c3a9835f09b620e431484f31faa03446ef802f03a62cbc77f80891ea60f841fd804f02361dd47b3821900a60da41bd8023018102164198575015500c60728117006202140fe402388e601040118644821302bc04d835f0772137c07280e7091d03463148bb50afe21d4258833511ae1a1427c8924819b0ee4189810881372e1c5d9409181662eca013cd55053238b421f8ef5003e03447368475107235ac05780251766037c0858ff700a23c346f984451c6a02045b186f7170e3e1c04d8025003e2ecc05780d102162e1c7c38ef51e1a39b46aa82991c5a037c0288df3088a02045b189ff087e11d437b8e351fee20e46b583b909e63f5426d835f0ea63d7c0b68317062a390472580271dfe0f4c0488f0d004a13cc7ea8ef51aaa169c2088ddf01160e8c1e78f55019902467a5816f075e0a2431a8367091e0fec048805306f611cc1698ddf04c2255c174416f9aaa0a64716843f1dea007c0688e6d08ea037c5da80251766042c0288df3088a02045b186f71e1a27fc41c8e3500c602bc0b68759092a3904725802707a63bfc1878315062e3d7c3a9835f09b62e1c7c38ff716ca35ac2798fd51e960ebc1b38163091e0fec02782770122014c09e83f704860dec120847305620b4c6ef857f04c223bc2b181b903821cd447981ff012e0a44164861481372ee47a485a709ba043c6ef802f03a60ebc04d869f1ea62f2a0b6c0af06be2ecc5c383b909be039407387748223377c087c26105f5042e00f80c501a104263a9832d09bd03465d980b380a22eba057cb811765026e77a8eff1e2a38b46aa82d0812f11e4410409181ca0d82013cd6b175638b46aa850310fa009c4b2407b976a28c45318a6504de27c441e4073822204540848504802f2eac45f8d691aaa38d416680168067125424188a4803f14840578bad176a009400f8bb307ea1b9c37e82fb1771007e5da8bad004a2ecc0b483f50dce0bec5dc835f003e18a414482e91756232404d8bb6803f02bc5d98025175a2ed41fa86e705f62ee41af84db01a239b408780731dea355414c8e2d01be37741958081004a2ed45d98169175a0fd437382fb17720d7c057875301a239b45b1810f1e1a27fc5db813d1fee3d2c21f84e70dee13745168a3510a23e1c3a28875012e118c2798fd501ca29bc019831700621d6414384a116fa021424a82c51be608041658211022e042c2288d6b1afe2ec472080b30d86169400f808b1eaa024433f815880e700945da8f0d1dea37746aa8a031ad201cc77f8f15053238b406f832b01022d8c5d683f50dce0bec7a583af175622fc7fb843f09ce1bdc26e8a2d146a05a45dc87531f0e1d1443a809708c613cc7ea8b070afe2df40488f5f0f9203041fd8f6706f23d4c355807a82b3194c060410f804a2ed45d98bad07ea1b9c17d8bb9015e1342068c0af176600945d68bb507ea1b9c17d8bb909222d9c3a28875012e118c583857f0cde)))) (q (q (ReplayFast.packedGroup 6 0x37c04088fb1766009402280411e1a27fc5d88b6509e63f547fb843f1cda11d437b8e411c6a392c7c387e5175635a445f862911ae00a40de807f10ea3d2c0138089175a377c26e801f1ea620e40188007128e014c1c18b71067a3fbc2b08b810a420c9a020cbaf002e01ec5d8822d04562ecc0128bb710061234020806112d200544758b4b04ea14842e3806307722ed45dc88d30bc628c457c8a0f01ee1dbc34780591152013c35d406180822ee40128bb300522eaa020c07b0a42005c03d822b045a2edc4018baf0082005418040419766005c03d822b045a2edc40182b91dea2ebc6aa82991be6111471680df010223ec78689ff008a3fdc21f8e6d08ea1bdc7208e351c962ec47c380250fca2eac6b488bf11ae01fc43a87cb01122eb46ef8eff07a6091441c80071eaa01045c08bb2808301040148f4a808300c400f89470706014c279833d0682002418f85611fde0e747e58f5f008101165db807b175e2ecc0308baf002e01ec5d9831b011e2ec45b284830a3e0d7c2a580ab07720cdc02280af018a2eb2030cbb900c203145d640af802e0c6c28f8bb5077228245d880250afe21d45838591176a22cc57681a681572ebc00b807b1766147c5d580ab1762152c3f2887511ad02ae0628bac811f01ec00b8baf176208ac5d987e5011e03145d640938b8e0cc2047c51f10ea01843a28bb90292152c058407b97662e045dd405d881e032200bc01717762e045d94059975a1b9c1fa404397022eea020c64f0085005e020801717661d24020801717662ed402c8521170228f45dc832900e62ec202ccbb3002e01045d783df07c22ec43e98b65037a2edc5d583b900c6171c086405790c202aa020cbb317020104268805900ae2eda02ccbb3008213445dc83d70a422ebc02e8bb680af2ec45d98887002e1f4c4398751060e14845d9804107ae2ee402e87510626221c00b87d3176a28c42f7887306ba0dbc16f8715010a24d44cd4041976631b45c0801710e614845da8bb10fa6023c00b8bb10b52355414c8e4106ae2ecc5c38f8718da2e047fb88730a423bd45da8e6d0e4e11d45d5807b147a13541af8a6d07a20f7c1f084c11faa171c5b383f900ae2ed403d835f0a42005c5d8872717562ecc5c08a3d07c20f7c2e38bb7027a016400b852117662e0403d8a3d07a231b45d887d306be13542608b6714da218c05788390ef618c45da872717560f841ef85c707f216a46aa82991c820d5c77a8e6d08ea2e1c5be8b791fee010413988ef048e377c08f8df30f5a096c3a68b3516c61c4437b8eff0fe2129c0598f4b075e2edc5d887d306be13542608b670ef628f41e884ed176a2eac1f083df0b8e0fe47ea8f8705720c5404980cd17622ed42f982cf019503367e28f5f0339024e51e83e117560f7c2e3835f09aa13045b3877b07a213b47ea8a6d1f0e024c5da8af90aa6233c54587ff0195024e7e28f5f0339015e17b87a905922ebc6f98839006a11145db84f90f5a0ee409e80630e9a015c5b18115025223bc47080b31ebe1bdc02084ed1bbe3d2c12d84dd166a1c441d7819d1f8a2cf42a9842303f9023e5d6857f15fe017c5dc8a3d07be0f845db808f06be14845d98b8109aa13045b38bb5147a2edc1ef801717621f4c14488630c5218bc09e877b0126218402c8272811f023c4448bab0b8e0ee4035408f98da0c1a02fcbb5175a15fc4398a31065205c402f4059976a15ec5d98c6d002e2ec43e9835f0a422e0426a84c116ce28f41e88a6d10c602bc3188bab07c20f7c2e383f916fa2de45c383b90572257c0318791062a023c26a84c116ce2ec406d866700b1023e06680a3011e0fdc14785f70e2620b416782e90a8a16d41a688e7044a2bd42e589e4819b2ed42bd887302a2267433585b50d8e2bd4126812481972f5c10c40b391c22ed410280db11361c4c56a825111e901ee5da8bb3002e2ee41948a310bde3d245d885a91aaa0a6472083571dea39b423a8b871f0e2df45bc8c6d17023fdc439852100f62ed45d9801717720ca45d887d310c618bc5b2820501b60adc38987ff0c3501ee3d4873f0b8a26dc5d78df31bbe047c24b883904b61eb42ec8b350e9a3f1413387110dee0ebc26e807b1faa077c7af819c80f72ee45d88bb507a201ec0c1883116ca2f0406d407b97720ec451885ef0eba09cc03d8436815f2ebc58a8488815706243bb8272813f093c11b841880f33d247868ef5176a3bfc1d780788137106c40e4091976217fc418860e810b2d9438a8887105501ee2748a4280e7143c06d405f976a2eb42bf834515fe027c137405989aa0ddc353405797562ec43e98121021a09941098272802f148400b40538ca60efa018cb9106d1007e7af8366802f2edc00b8bab176600c45dc80290049005e012801f1766005c5d880311702015c00a805280af2ecc5d78751004a007c00b8b81176a015c01280311766005c5c08bb1176a244c48789251772178c03d8baf13e21c3c2ee868f110e02343a88a3111a62de45be8ae10c260884474858106de2a24289405792420f8c23e83130b020db41b5846480a7081c5dc8bb515f2013c41985810b060db41de880317ba0162027cbb90bc6171c03183b9176a28c44698317122227c422a8a0f0d1e066c02c876f0b0622a42a24031802e1bf45c08bb2802f2edc00b8bb0804f38b46aa86c303ba) (q (ReplayFast.packedGroup 6 0x4d4032825880f72594256806c80f313cc7e2407380861f02036c35500d7132c3e54065804207b45514061975e2c542934045928e2dc4022405f87fe09ca02ec88f0271016641d87c9128e015c51b86b307923d9c0198b29001207b418f85570069015e7e2804080a705f40d74041874e0f240198009063e00d4020843d1faa208a027c3d5188e0b52022c3830089004e3618012808b1ae415140138d6a1f240198947001228dc01a831e801b003400940438ff21de409940419fe2128a01acfef094500ce7fb8340806312641b3402f89321a72014c7d30109009e49282b6804b221c5d9402388fa00ca00fc0a90049005e14a8bb6802b2634507400784762ee2000cbb70002001c00a805f1765005600a8521002a005c00f8315061e2d2a00fcbb3003e1d440038bb10e4e2eac43980170fca221c43887a9170e0ee400a82b9141e2ed40008a31000e17bc16f8bb30ea22eac43980170fca2ec444388710e920ee458a8b990e2a02140bc83f70af60c14092401f802a005c00f830f062a2d2a00fcbb3003e18cc7c38e6d1dea39046aa8299000e2ec42d4835708ea005c00a8baf1be6111401c86f7176a03147fb80010bc62e042d3832905723d242ec8f5f09ba008c5d9801f0c663e1c5da8007057217647e280010b4e39b477a8e411aaa0a645d885a906ae11d400b8015175e37cc22280390dee3d2426e8f5f0d3a0dc41ae836b06da2f740628ff70e4e2eac03188391ad6178c5c0832908ce0814039892f0642377c01582bf0369008e102892f005601e200fc00717621c9c5d58baf00c62ecc00085e3176a0ca443980170fca0aa4164801f00ca09e4098401f976a005c003800117660ca400a8bb110e61f941548b871f0e355414c85a9175e37cc22280390e7e00ac77a8eff0fe239b4720835708ea1bdc253888b0592377c2f78a31136e03147fb88390e4e35ac5d58b8116f2007c5d78063077208f44d3401f81b60aec15a8f0d1e2a06947af8388802b2e2c5d94001800205045d94001803e00545d980010ea2001c4398bb9002e1f945d88887170e21c41dc84df062a0c3c5a5401f97662e045dd4015976600043a8800710e6005c3f28797175500060008bb5000e2ecc5d6874509762bfc2bf8463068a2ee4013835f10e6005c3f28bb1002a2eac1dc801f051218bc31a83f90ac609ec477825f04e617a45bc8b7d10c619ac3bd86bd0d7e11aa00fc007176a2ecc0008787175e005c0138bb9175a2ec400a8bab07721d14231835f10e61f94154803500d613e4073801f061e2d2a00fcbb515fe15fc0038873141200c44878056802b1c9c003400197662ee4013801700020ae418a830f16950006013801700020c541878b4a8003007c5d98b79004e00a400a8bb5000e2ebc07584f9005e2e045d88873002e1f94154888b1f8a3f547a58d55053237cc22287ad06863bd47368475027623ec37b84dd0e4e35ac72083b910722ee41af87871f0e3fdc26f80e7169600047af80311bbe00ac77f83af024e199401182be8063001c4398bb50afe085c497402f97662ee40138017005e0ae418a830f169500be00a800717621c9c5d98baf00520ee403180270f0e21cc5dc80170fca0aa41648b79005e1d64032808303f900be44582c9000e296c5da8b6506be005c26f8a0900da039c326892900ba23ac37c8b4a802b001c5d88727176600a45dc80270f0e005c00a82c905ee0ae418a830f169500565d7848d00c60eb4041806506020052014c00717561c9c5d8402797662e045dd40239b020a5c0ef819c803f007c28f801f1772008c5d9854b176a2eb42bf800710e605a42318aff15da0d7c1898bb100ae1c9c06340239766007c5dc851f0a96008c0628bae8047001c5d98873002e1f9415488871761007e0218bb2800f2ecc5c38bb11766001c5db8051000e008c5dc801700f62ecc5d8802514b6009c3f288870ea214840178029003d00be00380170fca1cdc5d54029845608b45db8803176a2be45dc8bb100c600545ee804f01262d2a013cbb5175a016417d402380f6001c2908bb11766008c0288bb6804701ec1af8017045a08ac5db8803004609fc1174023800e005c3f287371755007e58a87f6800f01ec7208bb11aaa0a64716843f1dea39b423a8f871766037c0128baf1be6111471a80811c9623ec37b80451fee01047ea84f31e1a27fc00f807b0a42001a00fcbb91e92169c014810f09ba07745d68ddf1072022c1d18f530ca619fc5c085210181001e5d98025008a2ed40208bb7000e0ee403d835f1dea2ebc6aa82991be6111400b8e2d01be020447d8f0d13fe08ac116880317622d942798fd51fee10fc73684750dee390471a8e4b18263e1c15c8301141231b45c08b7916fa009c41c801f176e0ee45da8a090572296c5b280170fca15fc43a83a50552164433782c910fe143402e88eb11c20cdc1a4849513c21c3440882730a6205340aa86c502ee07542c28bc70b962a14141401f9bbe00ac0178eff165e022400f83d3048a3d2c2d3802907463d540188b910181007e77a808900220d7c7868bb709e63f547c384dd03ba007c7a9803112520b8c7af8f670046030408a8f7310a611ea013cb7d16f231b452d8bb515f22eb4231857f10ea237c2c8866f0a1a0554370827315c212bc55840079dea2ebc6aa82991be6111400b807b1c5a) (ReplayFast.packedGroup 6 0x8a40c380c507ee216425b853b03ce07c452e407d910e1c5408c85ff005218544218228809716242004049976609c418b8bb501c62edc38a8b150002135c60f860900920ac41568bad016e2bfc3b88a6b14d212ac4a2813901ce15dc01a803316ce04542e980c107ee2e641614049976a0c5c1388bb7062a1c54304812d16f22df41878c1f09ae038c0708001009200ec1148459100624a40a88279027200d4019813116ce08140608bad17ba16ea024cb150ea21c544438613025e2ed4138800301c62edc070800100fa012c0248bad0f3e1e9405b8aff0ee229ac53489450efe04e4073803500662d9c4ac811504ae0fdc300861510aa025c114407d80ce2c543a8861304e22ed4070800100fa1e9c05b8aff14d629a425580e7026e2eac3bf812b04a503064438003176a03840008aff01ce15dc3bf811507ee030430a412d89ae2c540b1815b175a0ef44a280b680fb019c30980e100022eb410f81cd03f62bc42558089026e2eac3bf846100f9049e186874100661662074c3c30db1038e5d984f480fb0124096807c814315dc2b1408d811a2ec2045c00101c2169c7af8e2d0f6e3d241fe8371001228dc4a387c903ba1e3c720408781c2169c7af81dd00421f2405e808b008101ce5d6807307a22ecc01d84d7170e31b43048bb1000202bc1038bb70aba200c06983bd0b322eac093835d05b2197c074407391722eca005c03b1be2002c5d880730e4e35aa018cbb300762ebc44380a0805f00bc01885a7010d03860008bb90c1206545db80e1170e2eca070c38b06be03840718929016201d20cac8b91765064e33880af0fd90236443808c829b00ec2ae8b4b0f6d02865d78715164900de5dc80a109b60d7c1d58036825f2ebc3a8812e81d31bfc1b1400d8a3e0004006851f00020d7c26d800f0299007e01d8af9003d0216071855d0109035e28f80d680830484020406181de03a4030419194462242063c0c7177103ee07d8bb081a303445d7418f97260002023c03b008d01de01d807680b703b402d4015802a127c5dd404f809e2eba087c31d021d06263f1800080ff01fc5da417f88ae2ed20bec3e102421bea0b6c285000100d61b7852c806700cc1b5817c806700cc1af8785176500ce0be8bb502ee000406e8bab0c0e2ee44268b6517661cc413c817f05120814019803b006a05b4489875b03122ee413c884d040a00cc0c7819105220f8438f4191820e2d9430382ad0305063e5dc8799175906262c38273031209cc38682ad030506265d6857715fe21640ec418784e61c340ad84d70452032c30a418380762874086c0cb088500ce5d780330e2a2c542ac8924806b09e45d9803b040a04c4492803511ad03965d58889175a1c2c5d787e10c0e03944268b650306036c47381750a320ffc52389f30762212c08681db0bad060e5d78bab0b2617341ca818f109505b61028bb30c0e2134444827911ae00d409889f10526161c0ad84d70452032c2fb405f8e1a2a7402f40358562181c16e8836806722245d7874b0e2a2c543a887cf0c261fa413781e907b5002635a8033006a05b4004417f82fe0dac000822b0e6105fe3c28bb282fb22e45d9417b84560ef20bbc36f0a5905d65b283c682e30f0c50d839a82df37cc5d7803b1c5a0bfa0b6c121063d02a609080a881670484059405982420162022c1210089004e09080128067048401940578242015a038c12100e105a6090819e82cb048439041598242064a0aac1210b0101d6090807482a304843ba414f82421d4a0a6c1210a650526090870282830484184413d824213c209cc121097d04ce090861c824f048425e40a981522eea091cb29017904865c08bb2817b3d7c2d38b18808f02bc103826c803f2eb405784d703f6153c0238929174a207400f8900806f02f41be401189ae0f5c28d8bad034200da007c00f00220c74119403780022eb4156803682370c641de4115822a2eaa07bcbaf0e2a045c3098485161e03da08bc7a30f3e256208ac12d11f904461eb84d7021611b452b8163142a147c39082eb04da2d2c17681470826156c0bf817a821f068c0718896821b2ebc1cc85bc821711b40b1862d101102f605e81d0804338b401040ab8fca02aa084c7e71026061417740cd828a16dc0b580cc81f72eac30385f1124a14f207bc8eb0a1103ae4f880e680b72ec407d805a81cf1df404c40e593de28ec1e2405d89ae028c331880d03220902010cb290042017206fcbab1762181c06c853f08a5036e5d88b65079a065206ccbab1762181c29f819481af0f5c18986871765034658a8548819b053c2ea40cb812e2ec2064ca23065d031e0c38bb1002a17fc3ec40c597621c2423c861a8183215404b40b380b23f54213819e805b2edc1b683bd100600b419f40ad815a033c06b8bc4807700ec00040b197720b94375408981de0222057c4d70b4100ee01d8bb2815708c45d840079462001a054c3d70325029e5c38bb281270edc786408f97562ebc2c686210555022e1b98f5f1ecd0026304800881132ebc0748a7080bb3bd402e4085862a2ebc58a82750796225a03ec21f00f901667e280d907fa0dc47e283b700b1020e7a483af10763d245dc87c906b207e424b407f975a15f43d187b100fd00de2368163006e202203fcbad0afa029a009cfc510de13b40094065975e221424340218042))) (q (q (ReplayFast.packedGroup 6 0x3f5403785bb06aa01ac59d80088027004c07680da802722e4149800b175e0384000813112d627c413a858709ae006c01a836d077a05ec494815b02662d9c00e88b900162ebc01d80e1026209d400d817b09ae0db4494813316ce0ef401a8001002627c44b582930b0e2bfc37285770d221a6434b809f104a061c5d8401d975a0ab438e8bb10522181c4268182803703840988bb7170e004c1dc800101ba27c44b582930b0e22e40058baf007605f43c880c90b3201c44018a6d015e08b45d68bb115fe1b942bb8af10d0a00740808677020a0172009c8b9170e39b40058df31ad2010c5d7803b1c5a006c5d688391bbe1b74036816f01022d8c1a589f112d60a4c07081310b0e2edc13a85a71ebe3e1c00080af1dea24a40398bb11faa004c7868b3d00b23d241af83ab02ca19c40c988af061e0bd4074401b92d60a4c5d880e1026227c42c38d690036002c6f98043003b3c3457f88b9170e39b4005816f175e00ec716808116c60d2c5db827501c2169c7af8f870002004c1e883e107be3f541de8731007a1e440648f49115a390477a844f0f1e2594134805880272d944448b8711720384000801300162ebc01d84d70c0e2d940708001006a0ef40bd884d02b6017c114801c8027056403a82f9061e2a74009401d8196185200dcaff15e22ec444488b900162ebc01d84d714da09d4070800116ca181c00d8b65176e09d45c388b901c200040bd8b4b05f20c3c54c80128037056442083bd109a061c0ad83ff04522a64086401381d21662004c4290011002e5d8800b055e2eca005c715162a03840008bb701c62ed400987e517661d44443800b045a304c1158b65040a134c0c0848107ee2eac0bc801d00262ecc5db871516ca1f942408bab045608b4000827500362d2c1b58803077218242cc401d804e2e1c304816710060ee406e839b0b320494215811502f603c407c80f5047e00fc06a81e70fd1006e5c38bb280172edc05380010c12004c5d9802505120e2c7a4801d00363f147c38e6d1dea002c23a8751110e00ec3f485a9176a038c78680e11ebe0814098892f0a1e377c015811f0052237441d8039026a06cc4ff8083005e2ca44a38333017a015a012c01d17661d445da80e301c21ea410280270fe6023200ecbb3110e03b407784c880372ed40718b1514b60072009cbb300362eb45da80e1040a2d94071801301d6016a009c609176a221c07180e1040a0a2c0098bb70e2a2c545d583b902f2014400fc53902d1006e4438bb501c208140718bb70002006c48989f100a2249413c860902aa05a421684270e6e0ef45d58085077200b200dc16300020ab444380e3176a0384102828b16ca007c26b8013176e1c5458a8609170e2df45bc816d0036135c5da8bb7162a29ac0288b3f02d20f4404d401b826209d401284a9015e246c50e892902a204cc4208033077a276400d804900021c740cc820f03e207cc018809901d625ca024c12f0112019c5d5803107720a7405680ff08e2013410e80c10399006e443800100361e7438e80670b2607c4018cbab0772177c14e4025910e1c5458a803b003600ec0718bb501c208141458bb70e2a2c54000813112ba02243d48bab0436201440383b901ba09ac061401f803e296c5da80e3176e2c5407082050516248448980251766249402880730fed007e52d8bb501c62c5439e854d04c22eca00ec28d17661d442a6401b8ea2221c309401380262e1c5d9401380962eb400f801d062e2ed45db8715162a000418a8bb30ea2221c59e8013003629b41e88929015e2d943e981850061006e0fd84d70e2a2c5440e8139041a112c5b38ad9155d004e18b8bb5162a2ecc59e8fc5110e1d447368f8709ae012c6ef88dd003e00745d6815d003609f477a80e31e1a03845788a6d095618240998159029e025c052805316ca3d7c01a8f49092e1eb41a18475027601245b18a93151e06cc4ff8fd507fe0ff41b880128093038424b8fc51cda2ecc77a8bb51e1a1c5458a800102762d8c0d989ff07fa0dc403e80e10762125c09488cd11c214ac298801315520f04024407d80fa09ca025c317176a038c5db8715162a038439e80b715fe18245368a6b14d212ac26b81330aee2d9c3bf8bb31342012c0738981047209545d58aa902f210b4024c427002d007e5d98001013a1c5444384d700920ab4406801f0fa620d42694049862e03845d683eb0095007e15681630495007618b8bb501c62edc38a8b1501c20004024801d000a169c5d98751110e012c3048b87183e0c3c18a8b65003e2ed458a8b3d16ca39b47c38ddf11ba2eb444387511dea2edc38a8001012e2c8c05287ad00a60d0c23a80c51c8202cc09d81851e922d8c3e9808a818b2d9473688870ea22edc38a8b15000202cc09d8f4916c639044438ef5164609cc04587d30ed9007e2558af1003e1fa408e80e1040a2492029c0ef01da2c545d68163110e1d440718bb70e2a00040338179025e014c5d581eb12e60262059c14d0f6e1f4c08e40a58872044a04bcbb50e2a2c5407080010b121fa42b8879d003e05ac3bf408b9e1a27fc308868d1676135c7e280011c5a02bc3c7892912ca3d7c04580b3014a3f52025c317176a2c5426b88870ea2038c5db8001016e2bfc3b8860914d629a4255894502720c540738577077a2d9c096804b00fa09cc4258749108a) (ReplayFast.packedGroup 6 0x2eac00e83b90002037439c8715110e00143f2817b06c6060426980170e6621dc43683f7022a0fa43ab812b003e03c40b08012803f0c4c28f800101ba0ee400a8bb30e72221c14e817116fe03da00ec3130a3e000406e83b9002a2ecc39c8887082a28845bf80a906c6286c5bd886d01ed001e0118021176e0c4c5d98bb1110e147c1f187510e2a2ed40188bad000e147c5da8bb7062600c45d68bb10e2a2ecc3a880230042221c0bb802b0c0e016c39b81f5088600b44268bb305f207d41dc801d01a2019c00f401d803a08240d88a9f07fd00b6072896b0a3205d41d8868b01a100ae0168b871765001e0a0802b005e10b45d58a2114460ee42428007015100b6011851f176a2edc1898bb100662eac1dc819102ee00c45d68aff176613d43a88025110e0014000829d006a09d40168023040a2ed2016c08d00160fdc08a83e90eae03e409580f104fa05840168012806b2edc5d5851f06260ee40108bb30ea205ec5d98bb1110e007c03387ae80632ed45d984f5176e11f4011802106262ec40008755025e019c087802f077a09e40a38131086201843e1833e805f2edc000802b0c9500b65d887d300fe02442aa402b9766016c5d88607176e0c4c28f8751004600844438001161a259c015851f0fca02a2015c02b176e00043aa8414805714fc1c780fb0a7a088c113858d06461e543df83a90b9d00960118bb706262ecc5d888870a3e00041af81891756181c586853f004a0d7c28f8b670279009602d838f02ea03ea011c51f17720d7c0118b670279008e5dc8bb706260d7c000851f03122eac5868bb117661c54011849301b100865db83131762147c5d980010042035c5db402197720d7c0c48bab0c0e2c34010878b00462d9424980d880470d7c28f8bb30002003c006814916ce0be2010cbb3110e00042a080230f71001e5d98bb1110e1f9405581850ec61d9450f897a800b2edc26b800707ae042c002401b8002046c20a400580362ebc5d98751004200145d98baf1762221c58a830280470a245f88126804300dc000400580362eb45d78067004600142c68021175a008c5da87991765001600d8baf17662234033851f0ea21d540008313000a03741dc8699141e02e424a804f0039008e1898bab077202e401180688043006c5d68baf17662eac4468751000a1a94139400780362ebc002851f176600045db8313176a00940bb835f06da0dac5dc88d3000e03741dc819115f2008408c810713ea05fc28884770a5e13a4051818b00562eb410283bb011900ae334835080432edc012800700360d7c5dc8005004209cc000851f176a0ee418980dd0322234c5d98af9028a04bc5d8402180362edc1898007077200941b5836d00422eca011c0b501761382010cbb7175e1d4452d8b1510d6008c17880b90622019c0b983d5028e2eb2003cbb70626006c5d7800517662eac446802107861d440158025176a00140bb835f000d00ae0168bb51766006c012835f00562ee2016c27314b6250c011842e80572eac5d7858d0ea2223458a820501e625ac0474007820e04640038bb8804f2ebc4468bb1030201844924021803600845d7402580362ebc0008bb70eaa1054189851f0b320f0c010cbab176600045d884f516ca181c06f8037131e05d200ec70b0bf9006e000803701ae2eda00bc2b1055a08c45d64013847e304c124400981c2081407080090bc62ec2004c6090011002e5d8826f124a1942004c8b9170e39b4005816f175e00ec7168df3002635ac021808116c60d2c5d58001176e3bd437b80dd07163d241dc8f8701c2008445c800b175e00ec26b8b871cda05bc7168df3002635ac021808116c60d2c5d58001176e3bd437b80dd07163d2403183b91f0e03841b6836b1ebe169c1fe8f0d001222e400b816702b60ef413a80271761005e00988b9170e0dac1b684d7175635ac5db801d11722e1c736800b02de2ebc01d8e2d1be6004c6b5804301022d8c5d5800105262edc77a8f0d13fe03741c58f4901c2169c1a586f71ebe0ff41b68f87176239043c781dd0f92251c1c1801b00162bfc5c38b7d01c209d448985770efe00940a58017031a095c2928392802f22e41b6836b04da00040058baf17560ee4031803b09ae12d41148bb101ba01dc2598b6701c200d444c80cb005623ac4ac870d088615ac39688591132002c5d78bab00c600ec07080010c8e25640c3827d03b20fdc230871d096e07bc00b402b819e22e425a8b6701c200d40058baf1756018c1dc800101ba259c4f583f70ad60ec425b827d057a0b1c152872d054e216427e81d902a613ea012c91302bd006e137827904c2034c7e28ddd0dba01ec00d401d803a09bc13a8929169604e2004cbad1bbe002441c82ad02c615740698047031e2f7436e84f300da146c5a58fd5157a024c41d8229012a1f243088024804305f4038859907a2200c7ea80af176239045d68ddd1ebe1e3c36e85a707fa01ec786809310761f240108947017a0e0c0228079008100960918044803b39b4005816f175e00ec7168df3008602045b180011dea3c344ff80dd07163d2407085a706961bdc7af83fd06da3e1c13c80d31bba1b745d88e4104c21e3c7e2807b06e2006e41d8086801305bc5d7803b1c5a37cc6b5804301022d8c1a586f707fa3f141b884d700022eb46ef807310720ab40b18bdd0dba)) (q (ReplayFast.packedGroup 4 0x2c540ab8001053a21445da841513ae0ee406e82ad176613d45d88715004a008c01088870bb62be406389c3019a1c64470874f04e6047418188a3028604dc321400b802228543a887d3021100165d9800700420012001c00700422ecc0028bb517622edc0108023000e2ecc5d5801d06d60db4189851f000203741dc80150e721c5401288870322000c4eb82ad162a0c6457f87e7108a184c0bc89590ece0a7c014884b07fe031c22e81210221000e5d98875004600940108bb7175600040018a2106260a7428f83b901ba064400a8bb30e7213d45d88715110e004c3cf87a307621ebc033813f01fa1924092860b07ee231c0054013872a184c56b857f09ed00165d8860712b6009a001cbb1176e00840118bb317560074189851f000203741dc80150e721c544438003071a00140118021071a2ecc5db8bab176221dc436801e800b286c5bd801f022e01941ca8ad70afe13da001c00310ea2eca001c02300422edc5d5800106260a74009851f077203740c88bb1000e2ecc27a801d06d60db400a87390e2a221c00287a90a2a1f7c00b84430056000c00c8055022a0f9405f82fd05ae12143cf83b113ca1384473835b0142002a015c0010eae040c08285b2802f2eac1dc800101ba2ec41fb80fd024a019c3d7401397622edc01080231766) (ReplayFast.packedGroup 2 0x5d988b900022ecc0048bb480032edc0018baf01ae147c5d9800117720d7c0028b87001d00165dc835f000200140588b4a800b2ecc5dc8bb706262e1c006400397622d940108bb717662ec44438001000e1c540018bad0eaa0ab40028bab00362c5400580070a3e2edc1898003175a1d540028bab0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000804000000000002000000000000020084010000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000804000000000002000000000000020084010000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000804000000000002000000000000020084010000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 76, 86, 91, 101, 157, 206, 215, 231, 235, 251] 0x800088000804000000000002000000000000020084010000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
