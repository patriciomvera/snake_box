import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc357f2fc)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x110197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd259d338)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c63867)) (.fork (leaf 0x13623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb2d5e2ba)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822844f891) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xeb5cf252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3a472865)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c457891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x128820)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102175) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd9dac248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbbd702de)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc758723e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe2dbe24e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45588d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4346)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12b826)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac678cb)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe7dc8250)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11018f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x87)) (.fork (leaf 0x1131a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe0dba24c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd45a1246)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c63867)) (.fork (leaf 0x19626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4d62234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xed5d3254)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b454831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbdd742e6)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf55e3258)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x108a0f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120810)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe3dc024e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d432835) (leaf 0x133836))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd7da8248)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb8d6a236)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe95cb252)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12681c)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e80c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe05b924c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x123816)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11a804)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239452865)) (.fork (leaf 0x2022043f841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb215c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12589a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbcd722e2)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc7d8830e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe35bf24e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda19426845)) (.fork (leaf 0x1622b45288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x124818)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb7d68236)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf05d9256)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122814)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea19431845) (leaf 0x129822)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x14224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5702e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xde19c2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x15229c52889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc658523e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0x102a03) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb5d64234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de39c678c7)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xe75c7250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4780f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d88a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x1ca2b452825) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12d82a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635469853)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc9d8c240)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe45c124e)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1942a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd8daa248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb9d6c236)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf25dd256)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd1d9c244)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1922a444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xea5cd252)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144681286))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6d05a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc3d802fe)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdfdb836e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x115197) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d239c53867)) (.fork (leaf 0x19623445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12a824)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee1d439863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcb58f240)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239462865)) (.fork (leaf 0x2022043f861) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12581a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbc5712e0)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf3de0258)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc758730c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f42e83d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba15426845)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b806)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12b8a6)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcf597242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc558a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc05792f0)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1111a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba372)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd4da2246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb5563234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d80a)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x1722c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x120890)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc037e)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd85a9248)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb956b236)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd159b244)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19226444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x15e29c4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdedb624c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e88c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4d82302)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe05b9370)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac738af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123896)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121812)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdb5af24a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf4de2258)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469853)) (.fork (leaf 0x10416f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc8589310)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe35bf37c)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x114a27)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124898)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb8569236)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf0dda256)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x122894)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1298a2)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023c440871)) (.fork (leaf 0x15e2ac5382f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1121d1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c6789f)) (.fork (leaf 0x104a07) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6565234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x107163) (leaf 0xe75c738c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc588af) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12d8aa)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c436831) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f87d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c457831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd95ab248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba56d236)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x12c828)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd1d9c336)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x11e23445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc357f23c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20e41b2883c858b0b24162840e8a830a7c152841c8a7f3a6475444b38966335229ec4b319a514a62598cd08a3312cc667451189663332248c49117d5143e2488be88a1b12445f3450b89222f92284c49117c5125e24b8bdc8a0b125c5ed4503892e2f62280c49717ad13fe24b8bd48937126c5e044fd89362efa27dc49b177913e624d8bba89ef126c5dc44f580162ec2279c4ad16bd13be2568b5c89db12b45ad44e9895a2d62273c49f167912962528b2c89c7129459544a7894e2c7a257c4a71639126658784af09322c0226fc4af15f913764f685ee89b327c4277404993de0122019c9eb006513261b189fc898f265429386e6898b20744fe8373068d130e1ac834889830b54207440993ea102425fc5f90d0d12f64fc83fd0977090414844b98d1a179433144b78b82170c50544b599d233ac121c24313f112ce66480011995048e09189f48953251c4fa804513f1014e13f8053050d128e4f9866314fe1982250cb35166e01be294806f13f501f629e807d13ed126e5da843f176d125e5e88bd301d318144fa80e90c0e27da249cbed17de040608089f30c5627d2248cbdf088a2f820f6cba3174228d45bc40b181622e32005c00b173a2e34245800b095612b45ce81ed169e2d7c5b8800b095a127c5ce81ed173e2e145c38b7916da2d742598b4c89172d8c5198b6483db2e345a28a27168d002e25a81ed095a2d842558b5309522d0c2528b330926124424b849b0942122c0058ea71d4a2b0a005c00b15a1122e2458ade89431284574449b89362bda24bc497160d12462488b168927128c59241ed895a12ac24f84a5094e2dd45bb8b6516be2d3c5a88b47167e2cb458f84b70932124c57f8b0115f62bbc0f68aec896f2c3c2c98b0a896b12b4255849f17122e2c5bc84b116e22d7c5a884b3967a2cd45108b3689632de45b18a2d16c912be2578aeb085e2bb2257c49315dd12b65aa844116ad12ae24f84a91681127e25584ad093e12642498b1116262c2c57f8b0115f62bbc0e68aec895b129c59044ab894a2cba254c4a9094e128c59144a9894a2cc2253cb1900062c6a252cb27086a2ca2251c491093e2c52248c49709222c1224bc49b092e2bd224dc4a109362b9a250c4a109463a947518ac08947002c56744a189162b7224fc49109322c0a248c49709222bca24bc49b092e2b9224dc49b093e3a8c7508abe893f002c566449b89162b6a24cc49109262bc2248c49709222b8a24bc49709323a8474f8abc8933002c565449789162b62249c49115c2124c24b8e9d1d362ae224bc00b158d124e2458ad4892312442498e9f1d3a2aea249c00b1591124656b848b93de2b4a005c9eb158900260048a7d001512260048a7b001511a60048a79001511760048a770015115e0048a6f0015001e0048a51001500160028a1b000d11160028a19000d11060028a17000d000e0028a15000d00060008a13000510fe0008a11000510d60008a0f000510be0008a0d0005107e4f889ed140d10764f789eb1409106e4f689f11405103e4f589ef140110064f2800a87e3278c00543dd93ba002a1dec9c900150eee4ac800a87731f0c00343898f82001a1c3c7bf000d0e163de800686cb1eec003435d8f72001a1a0c7b7000d0cf63da800686371ecc00343178f62001a18ac78b00050c263c4800286031e1c00142ff8f06000a17ec78100050bee3be800a85d7187c00342e98c3a001a166c61b000d0b2e30c8006857b185c00342bb8c2a001a15cc613000d0ade3088006856b183c00342b38c1a001a158c5d700050abe2e98002851f1744001426f8aae001a136c555000d096e2a98006849f1544003424d8a9e001a125c54d000d09262a58006848f152400342458a8e001a11fc545000d08ee28880028463143c001422f8a12000a113c503000d086e2808006843313f4003421589f6001a109c4f9000d084627b8006841f13d4003420d89e6001a105c4c9000508262638002840f131400141f38986000a0f6c4c10005073625f80028377001c25e80048373001c25d8004836f001c25c8004833b001c25b80048307001c25a800482fb001c259800482f7000c258800082f3000c257800082eb000c256800082df000c255800082d7000c254800082cf000c253800082cb0024252800a82c70024251800a82bb0024250800a82b7002424f800a82a7126c004412f89260022092c4910011047620d8008822f0e2400440f5849e0012079c24d000903c6125800481df092400240ed848a0012075c21500010366109800081a3084400040c784160002062c2090001030e1038008818303d400240bf81e6001205ec0ef000902ee0768004817303ac00240b3818e0002046c0c30001022e05f8000811302f4000408781760002042c08d0009020e045800481030224002407f810e001203bc0850009018e041800480c30204002405f80fe001202ec0630001016e030800080b3017c000405780ba001202ac05b0009014e02c800480a30154002404f80a6001201bc051000900ae0278004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x201649c89229007094c4fc480193ee01ec100819a8d031a044fa42c98146052c16447ff831228e40c647fd88160fdc50447fb9c8e252472447e59a7a0a9c69f42c9886a0b243f2471998de1c6463847759b1e219c6c84707995e07ec656470398fa31fc6378c7118c6293c62d463990ee282a30ac70313ed0d1e4fe834714560d422c2c9f7090601d40cd456d93f616444fd82bf06b20bd2095c12b13e90d361a68a5b068d13d6431885f141513be241819a86ab27f41aa84e786d60d42265c62f0c6a106a0fdc1fb0eea27da0b0c16102be103a1bcc37706f212c629d85a6887710ec4ff44ad93ea180c33f433b8676219c4fd44ab89d60a5e14b89f8893f190c322841a893710bc26544978c7e18e420d44918bda27ca196c9f70bf61c4c38343298c2a27da156c32d06522822058cd3d055a34fa005c7fb0ffa124424b84a5179e126c27784e70016127c25584ad17622e845d98b63096202c45b28ba30ada2cda058cb3d16a202c45b28ba30b0a2d1a058cb5f169a2d745b98b8501622e62273c4e716da13d40f68b8089df13d40f684ef170a2e6c0058bb28ffb124c5fc47fb97f6302a27ec49317ed129627e87fb09da2e6c25284ef170d1fee5d784ed172a2e345d68ba3146e2e82276c4a517062e0425884a789322da2252c49909ce2dba24cc4ed0ff61ff425284a70ff212623fec4a116751fee2e78b4a8ff327e43fc8b0b09d62c223fcc9f51616011c58447f79976001c65e47f599ee001467c47f39a0a341c13089fc8fe337241c08dca8fdf27cc71e89371c7d1fb673484511ccd1fae74484891d1513ce74880091d2513be2738b7309e6173c2558b4e89cf13bc3f584a109cd1fae2e78b4c8337066c4fb47e993ee180c3b4870a8b9f2d1403e8b468b932e845d185cf0b92107a3f3c9f70c061da42d247e580d601923f1c44108391f8611b8265042d1f7e26986648fbb17e434247d9800209643ec47db939a24c448f47d9843e085a393c5210dcd0d8e1b183590e4e15f23ebc92f12411f562ae84d109951f4e40d851d0a251c06074807d0e02066a3e8c7af0f97156c2ae841a8f93148c21a881b0a56191a3e3c8ab155222b23e1c83713f51f064fa867f056a1a0a3dfc9f70906037c3dec9f70b9a1eee03a841c81bf27dc06f877c8f73363c6c8833110fe27ea3dbc9ff12f62ad44c044c185a213020d2c1a513ed10de21b89fe8f6b1db42d347b393fe26d44bd40ef863a03bc191465f8cbe27ca3d8c2e313f911464c9845113fd1ebe2d587850f5b16dc20f434b93fa02841bb834a828b050c0a2840e8f53263c4c147a793fa02841a547a387ca0fa450447a186c213242bf479d81ca066a3c8c14500c91e2e1d583a9081d1e264fc838105351e1e4fd883d155220fa3c2c5ab048a169a3c1c54105011e0641c89fa8efb06ac0d145cd8336068405e85cb835a10722e3c5cb0b9a282a2e2c8e311be2374470841f0b8a171c505477b9c36239470e477990f6220420f467f8cfe27d205dc0bb08391dce349866e8ecb39bc2438e708e971a1c54086848e6721c4436841e8e5f1db434b4129947604a2395c5230d8227ea393c52313f51c4614a89f88e1b309461c46ff98de06c463845978c46165a37ec5b90b7619ba37cc84113f51bde11782af08351bd6229818a8de318b42c9c5e10bb110262c385930b01092e2038408847f08fc12585ac8ddf394422e8e528ddb1d543b081e30dbb292c0ed46d983ea175a198cd8f0662364236bce1b1c3a23b4477841e8ba31d542e846d392fe2a9c4c146c193fa0d2c53383468d6318a449046ad9ac235da355cdd708ae376233bce730ced1a9e4fe82d3068d1a961cf84308d3f1c344fb46978eaa157c4ec86330c261d3233cc9f9080e0a5230bc6171cf919de30b8e7a8ceb237c46e8a0a87030e044fc46718c4617fc2cd466f935e2694505466d93e619ac33a8664887710ec52484308caf195c2d6466983ba291c0ec46618eaa157c2bd4657950216ba326c9f30eaa18cc326465193aa26bc3b789e88c9f235446888eb135e282a326c9f30cbe0aec32e464b8c662764491464986de27e2308c61113ed191e2ad85128c83179c20f4349869227f2315c44f0c43051c21b461f8d76176230ec44f086d186e34786868c331a3c3498a0a879b386c1e68e1c8c2f39dc2348e788c2b1dc430846138da61b4420d4611936e180c38145d590421752307c9d313d118362d38a8d0b51181e3b6855f0b4d181636786cd083517be53583488bb718cc49142318462106a2ebc15903b1175640f841a825b04b44fa45d393ee1c3455287048ba31d840a681da8b8719fc54d86808b830d1c4fe45778af22a342bb45bf869627f20f1c76103c516ce4f9865d1536196a2b2c56513f516964fb86cb136e1c0a2d1c9f90532296414a4299853227e212bc25704a2103a2d0c9f501ce0ffc091459b887e1b0c2ef85d88b3327dc06d81a48b2f27d42ff867e8b2b10fc2ef862f0bb1078e0a081e28b230cbc195841c8aab188c2aa4127824e27d22c6c9b513fd162e1c7843c88f711ec4e289f68aaf21842ab458985be0b84207456586ca20f42abc865083d15562ff85d88aa727d43448a970d05154652686e68a9f11e4218454d8f2a152e47088a88a93204440a841a8a8f10c42a2c2db05b2103a2a1c9f7034a28f40d0436593f6) (ReplayFast.packedGroup 6 0x21662498c128ff3300460947ef8fda22546d547ed8fd6224c6cb47eb8a22223c6c045118a2222346b645118a0222246ad45018a0221fc6a24501896a21dc69744b5896a138c280851119bd12d625a8d1889c71e6c271886f19411e6e378886d19151bc630f886918ed187e305886718c1182e30588591895182e28487f91875142627f8509184d13fe24984ff1829124e27b8493180500b6007800d085e010412b802c8be318dc21f85ff0bc6187a287c43f0da21bc2278c9570be1123e4e3879a891b271c305441993b613c21d7c419075d013620c804c882f123c20b4461891a118224cc4990a1d12be24c8b91095e1fbc5d444f7893213dc3f58b928ddf1bbc3f64897912e1fb244dc6ef1135245644b889a9217386471649059c2e38b2481ce191c55240670b8e2a91ff37c470248fd9be2380a47dcdb50a7923e66c68da291eb362c6d148f39b1a3682477cd8b1b4123b66b08d7891d7358c6bb48e99a72353a473cd3b1aa1233e2868d228feb1fd469144b3992a12ca466cc97096521c664b8870918731b464048c198d6320245ecc6d190522ee6208c54913f310c62b400b801630c2287cb9109ed1266287849916d5143e5b38b7e89e73a0427945059cfe13ca27ece811d09137e73f8e84812b025460d400b812a002c60e44a589be301204ac89f09fa143c2828095094a2f3244fc4df1811227626f8c0689e73a0c27946179cea185a3f6ce650fd9226e73187ec9013398440448999cbe2022377ce3b0ddd225e71c86ee8f7338dc3dc47f19c6a1ee22e7ce310b9d14f66e3853c8a53371429446ab9b861aac3f88dd08d571aac6ef48959b26224e6be888f9ad222366ab88899a8221fe6958877896a3452286cce50a191fd6673850c8a17338c285450399c2140a3f9ccdd0a0112d628887f30fea336c25a8cec8feb1fd467d47f38fe63422259cca9096521c665584b289f3329c27c47f7994a13e2274cca309d11c1e64f84e28a2321bc28887f7193a1c1c65847f78fee32fa437cc8710db31cc434cc5d10cf311c42ccc370ff3308c284cc1109ff124c5ff44f7974e12ba249c7ef0926142427f8bc7174a13da249c49317e11fbe5c787eb96ce2dea250cafb094114fe57c84a089e714fc27987eb1d1d13ce2798e968a7f14fc3f787eb1d191fbe2798e948ddf1bbc72787ef1c891bbe3778e588f731ee472687ef1c851ee63778e568b9f173c72587ef1c81173e3778e548a7b14f43f88dd48a7b1aac6f145298a521fc46e945298d56378228cc5190fe2373a28cc6ab1bb914362868519096a33d228cc7f51a0514363f98d108a17142c28684b519e514363fa8d008a171fcc68745038a06142c25a8cf08a171fd467f45038fe63432280c5010a0612d467745038fea33f2280c7f31a1512ce25985010e0e32e2280c7f7198d13e629e84f90e0e32da27cc7f7198913a629484e90e0e32d2274c7f71985138e28c84e30e0e32ca271c7f71981137e26f850d012a2f2c28144df89262fd2257c4af0a16140427c8bc8895f124c5f944a189d2173c25084e3095e137c3fc472b9b7613246dc45cd8e5615da2a3c5cd13ed03ee4ff84750a8d032621f80fb01c2032231ccd8f1b221ee431c47dd93ea1a343ee4489891227344f047e180021f823efc36106c5198e4f986910fbd17b64f9892f0bda198a3e9c4350fa51f5621a855b0fa51ea621787d48b2710fc2c94065886a01e40324791886a1e423bec7a913fd171e4fb80db0ef9171646e88df0b8e1712307c43f01f2038c06440098012183a2cbc59713e9191e21a864683c71d540f1465180121942429c92b1272248225cc4b913e50b764ff82dd0a9d155621f8554893b100c0048375093921462bd8a870b011cc60ed8a3f03bd12561af848907d212522acc52508821cc443e8558887310e44ff408f8882023a341c68313e91a2634489f48eff10e44ff4431886227fa385c70b13ed1c2638489f68e0b1c144fb4007800e1dfa342c68513e91a1e34389f48ccb19944f942ed85da27ea3c6c0010f19117622e895c88d311a44e547c5800a1f12427c48909290d461a889fc869f0d3c4fe484b8882156241fc83f13f520ee41d89fa8c1303a44f88608842f000410b483d907a27ea283c0030a0d115e21f80c885df0bbc4fd42f185e227ea17ac2f513f50e2e22b838a85e70bcc4fd4847886a0192421c42f005903de22280f68843117421045d9887e17620cfc19f13ed06860d089f68347068c4fb4293852627e232dc65b13e5210633189f28cbb19744f948398912278214dc29b13f10a4614889f8906f25fc4ff4835930227fa403c00913d1144e4bd89fe89f7260c4ff44ed92fa27fa219c43313fd129e21a85128917002424e409589f602545d58ba10b7a2e8a04ac80709da2e3424584ed171a201c04a84a716fe2d9c27485cf0942138c25787f909be2be450e8afa89172de45be848b094d02565b1809516c920ce0a081f703c91cce6c787331b2109ae132826b081d20c64ff89b70d961eda04ec09f013a103a417c7530a4e15f2413c66113e51a5660f8695184120961cc840e9047002424e44bf93ea1a3425f47c193ea154c3e08691083d207643a887d14150a564fc8291052a08cc02a841c8ff31fe458644ed89da2e523f6c7ed1cd920263f68e6a900f13b45cb44a189422ce22e7c5cf1691))) (q (q (ReplayFast.packedGroup 6 0x287429f87ea8a03128429f8a1d0a02356242cc4a10a7e21623cdc53f09421e6a582c4a10a7e1bc464445098a7e128428444ff8a7e128427f44f78a7e128427b41ed8a7e12840f6460b8a7e12843058c649177002c45d489f8016227a49bc53f143a128449b49158ff62452377c7fb0ddd226e3fd889a8f731fec3dc47f18ff61fc247fcde511fd23f66f288fc8a531cac294453d8e5636dc29e4b039bca37b2580cde51bdd2bfe072845695fb103c260823d06392bee3a98af095f303e407e840e95ef0414083840e95eb1bfc63e4af3925224b45054871833a136c3d7466393e6198c269869110e125261b785c08c6f1b1c36489f50ed2180c4a4841b0c6e08242564af18eda18f43a64aef9032206c20d4aed936e2bae4c788368ccb27cc33288719526197a3facc6f038e31c227cca1d0e5637943fd89f718b61bfc4368c7910ee324c27c88710a161fd468f88e91a6a1ab46a588ef1abe23ec6b988fd1b0e24046ce89151b62185c2948ac31bde19dc6ff88991c26389c3f84ae98d9627da573c1e90e6118864ff84790c412b964fb89b70c061c2a1a6c34d13f92b8e5d185bd17412b865b1856116c912664fd8d670662126256fc07d0a6a27dc24381a095bb25844564adb88361e4c4584ac5958a106a56cc0ff03ea078256bc795083d2b56250853f09fe1c342848695181d2b4e15082a3141108d62a082350535133e26b84cf09352b464fc87e51a952b3e3f28d46959b185c44c867715852a8e3828aa30c292b2e4fe825d15930d842f7c5ef0b7d2b1e1b782bf06392b164c78ac18f26229a005c53f17f62b04005453f978612445e244a193e6128426a853e95873a1c2794ac1894a025201cc3fd07c100be01c802f10852afe1b48352957b26dc4c243418682235a55dc24106de0c9a50aca1513e92ae620d86010b29083e2d6820f0b4d2ac64ff89b9106d2ab62dc85bb14152aae2da852f0b611e5e4fd87970a4e1e02554ca870df12a7e1c3835d10752a762da852f0b590ffe1ff83e08c8f14d43234a9b81fe2a560fe8668910f08e410b436786ce221c4fd460d8a7618322e1c5c313e92a364fa868d0bf21a021a0c34111a12a164fe826715070dbc1a34a7d931e27ea509cd5d1aea361c50949cf93ee26dc4e74a7b8a761c3a155c2ab083929e623b843c943707d450d4a778d1a107a341c68f0d0529d603e819a879b389c71483cd1c0e383a538c78f0f1929be60f813d184129a6637872118e1299e6148c2b095f1a5460787f8893335bc6c18d9883db12640f684ae94cb097c12c8a3294c7351c52fcd1b1a611aa660f86a91841296e2f284c78eba131a52ccd8f06723642528ca190cbd29364fa85f911ae0ba43434a499bf6383a522c7a5083d28b651689f49483137c2824a2b93ea12b43018a2a8bef311462642cd93ea27dc2fb870b059a1a1a51fc247083d28e6226843c8e4b31bc3928c708ef3363c3bc8d90849b09bc126883c8e131c2415b8614849f1be41278780946f09a4131840e946b05540ab840e946705240a5840e8bbf177c20d4a319ace35ba516c603128e12b4515c2110d0d284e47c894111f636c447e85291425289e03e831c939f27dc38989ce944b176420d4a219b0e367250eccd70456336250dc0ff03b1175e0fb85d68433197410c884081ef03dc20e4a19925624c45054a178996247a50ac9470959284e4808def140e28466ff8a0f9c26389a506c0ff13e90cee19d841c940f24543f886171132137c33b8504940b1c5420f4a038e2a212a500c1ff141127c63118627083527be6268c6293d7000420d42cb914e0b2c45749e985d60ae438549e78b622a2c2d549e58b6a14c42d649e393fe05344f0c44f0865277e1f983e08af3149c3ae857893bb27dc301853b137e18524e4c755139125ae4b589f693b7269c18e436386c216d41b149d588f227da115c797045627ea10ac8ad12c2085410d865a833f067c51d81a0939f17ec38549cb8ea22726312874c938f041408384c0938b27fc23c843a8c5727fc23c862a9383263c4ff8451028e10da4d9c9f70356036c4ad46378c7618dc20d49a98b8a25842698850934f01f403d85a68c6307d40f2462d8c6218b420d46598caa1964453499384da09bc003409787260e44207406985aa025c034498d85022954142498993ee06b403a819e930718b42c949818a4616d42be497f8bd2107a4bdc8ad070a229a4b6c6330e9925ae29787150d3f1a7c54c8708826f11e42438512826304c409b859092d305540644965881e0514064496191c2238c20f495d932213b24adc9f7034628a40d2412993ea04a409341038c6624bc493409984ba02640814825872e20924acc479136e27da4abc23d042d021e0448087086125564fd844f00d60bb2315c62b13fd05464ff844d02a210ca110c221042d25460708456929f0e9c1d2840e8f2302841b9835280d301e40348790929727fc4c784ec820700c408188428acf159c2534949860223424a2c30911a125066ce8d9f0662360c6b28d6e927b37dc70845199bd236fc28c493b9b2a36a249bc5111b0922566b58d84912735ac6bf488f9a863562446c4b51a59222668b8d2c8fe7345c69944e389c61fca383c7070fe521fe63a8c8890ef31d4647486f8c16317a436cc4918bd21a66248c648a13142461c449389263062433cc011831) (ReplayFast.packedGroup 6 0x29dc2f584a293971afc4e54bd787d60f9c54d89f296532ca42b24bd583f61a1c1a08a76974f13845cc4a4593f621845d3462394ae25842fc8a4511b117f64b087a511b105d60b581750c4617842fe8a24969701cc5a54bd3835e06a45044bd18c5227ca5e7c6c30d8a106a5e6c6010bb12f2e35c8abc9793104c1e98922889711442258834978f24bc4f94bc592b606ac3de4bc395ae29fc4c04b0199361d8464c4095960202545218c16812b02546164a43983e30846078a4318192d5e6aa8ba91aa5104e20989f8884b114421288348ea327cc3a88b08811f14742534077883a172c0368077169a2d5c0474bc182c22d6c22b4bbf98521a544f94bbd93fa0afc1b78b9a8dbb1b740ee4bbb899220f25cdc9fd04a62e6a318c1410c612ee63b5855f0b5925b64ec876b0abe25b25dbc9d9093e1dac5dac55f0e992ece6cc8d9b0eea35ec4494ba593e6134c5d24bb1928e29dc314868a975f27d44a385c28d1b27cc34685e710812eb603785809757180c4a388d0895312a40914ba985ae27f25d3c7950ff52e961088664944705bc51144e589ca0a425d0c4e50e212e7e1af8a08973b07a404d81da97370d641a846538b6e141c4288b490ca620ac4534b9993ea1dc42564b9781362b2a56bc5230b6a15fa54dc98f12c22b7458e85e715ad0e861d083a30d4104ee0508a9a826704cc09d85909447132c3d442f598de070c63842f393f60bcc51182f4945f076c51781e0949f263c5524a1793fe113453648c3925e285a45ec8c3117a31bc6388c6718b6293c62c4b958f1610c25b9c011002e130411b836f06392a964ff84ed154a13ea5b7c0cf0c1d276e5c68ae103d923fe4fe82d11291089e11382130b5d23f623c89da91f723ec47f453d8a7a23fa281c53d11f913a627485029603025461748ff960223fa5accb011c011fbe3558d951b5d143628c8a1d094214fc3f7450b8a1628742868d249607142c6904afb8a16347a355c6ab160514a66d985288d43028c5b7469d866227ec3bc86a10d3a18e2209c947082627d23b0c76113e52b6e4c78ada95db00545b94aeb93fe053c587422184d6103c41282209553157c57d494d83d2026c07f8630801325340044871830621c254fcaeb13fd294e57689fe92fb157c3b185b90b55147e35e851f0acd221e4ff898f12f9117e228845e87230994443438782f62d620abc4e114a501960ab80a305aa01921aec35d13f60e1c5548a9e847b0e44168823d0fb127b62288963086d1e6611589ed0f31299e5338867913a219a2a1c54313ed2a8e55189f687df26d427d43ed87de0fb45044b93931e25ea5c8c3a1171f0e8c2074b8b8d7e13b25c4c3f308062dd24d4c9a90f8d2e1e4ff878b08652e1605283489707263c4ff4b818ed21b2c4e44b7f93fe204c4da8aea910f0e844434b7d9b6214a25bdc0a5129d03f607e8b778086210a5bac1eb03ce28225b9c94f110d2dc64ff8813132a1ae45584b6f814a103a5b6c4d504fd2dae4fe837506a12da640989fe96cf27cc2688b0896cb178c2ec4b6393ee07d407081a496c323843d288d296bf0d0420f454383ee150a5aec7a5145a107a53cc15914f12d6e1cd839d081d211e051884696b305d40b586b5157113ae47d88fc808f011c27589f496af017c030818896ab36645a9cb031b5a1aaa0cfc021003227dc2e58073033d04fe60f813f18412d461898d7a969f067c4fb4b4d810202140c4407780ee020c0c44b4b804200644fb81f70a8d2d262be8a7f0afd29de3488a76968f087c1434b458d921b1c20d42e985d2107a59dc07d0a762cea4cec99d107124ee49d851894db27fc2198a6d0efd2cb64fa80ff1659275629789d4968717ac49788a6968303cc20e4185830a01fc0c54b3f93ee316438c8b3d98c631e2508cb01142100263bb80088b9706ac2e54b3b811e06b44fb4b39858e2cde227843c95cf026c573443993fe11dc0a38438966b264456e470398fe1c0c62c8c6294af258446b42c193f20a5c52b8710844308dc1608220966726d43be4b3193ee07dc0d7846d00f60682534ca690e4a107a529c6270f511e764fb84830f390a061418a5305012cbe5808dfe965b101c0914b2b94a60bc2594c523083d2c9e0748456964b14743c9841a96470c8c52b832096431dac30a4b1f8486090454bc8d9152e234a58ec98f15252c6e3aa89f296331afc4ca8984952722a454988ae962f1b2c4db8984962b000c19a841c8f0709543c146f993f61e4c4c786f88f1b1eac3c64b1391ca1082588c9b5130901ae17882f500d60874207423184160c541184b0f936e144a341c9f50ece1a0a1f1c3e313bd2c364ff81590a9d1eb62da87ac961716ac54485ae817f061405f8188961327cc2f5892f0cb9272e3b689ca808f011c4fc4b078ac215f252ec44d14f109f613e8a5d0509284e222841e8f2f27ec4ca87968ff727ec554883a8e571fec3958de51a9a357c6a38a12940f1fec50348978ff6225a47dc72b11f514666f2872b0a31173e3fd85ce8d571cac355489d8a7e2272383ca1d0e0d12d629f8a1d094212d46994503943a140a378c53f09421bc4647450b943a142a467ca1d119d129629f84a48927128429f8492812b14fc04a45118942287429f85111afd138e2508a1d0a7e138a446c4a10a7e2874446486f8a7e1284437461f8a7e128430f47eb8942)) (q (ReplayFast.packedGroup 6 0x24ec2508a41866235921e6cdfd05560f3444cc7b91136226430b867714812c062a287e08557381c70782aa95c3226433b4a1d93fa045c5cf8286822f27f408e8b9f1412045c1a84941983a27f2475c9fd06e61e9a446c551071113de27b8ae116f22e34571888c8ecb2d5c3b288ea8fdb1d944a046ab8eca2fb229fc76516ae2f7a28ccb5709ee2b84355450d96ae2b8427b850c89432d5c57084f71602146450e84a10a7e1fb46d444f996ae1d9427c472b96ae1d943954ad589ee2b8456a4a078eca281a447cb57111d12d627b8ae1160212d2378cae109ee1bc2476cb5711d91ab65ab86ac8a232d5c57084f716021442271c4f715c2138a437cae109ee21ba30fcae109ee187a3f5cb5709ee2b8458087ea90b32b8442c479b95c213dc3cd4b0595c213dc582450995c213dc28444ff95c213fa0f6cae103d91c3627b870c8c1713dc570860a917713dc45d400b89ee002c6208c56926f2d5c27b8ae1160224da30bc7650c2d19de3b2867698ef2d5c6ae4c3f89ee30fa61ec4f71879211e5ab8d5e86d327f45cf8a0906d20d42038c07100ce211a63ac60111a131ce1bb80a10b8131b62fc88e3155d28163898a0498d7149c3a9855f0f5a16044178c5d18ab0d9c13f4c43937e2eaa61ac0d708ad30ce04e85c0983b0dcc353450189ee2d5c5708d290a012b363b2889b15992f5e37f8c58977f026c4fe4af5892222a2574cc7b188a21b2539c92f0c66247a44fc4f715c22fec284480390ee13a21bec37d09151f0e23a848315d227fa3b2c7651cde270c73847658eca27da381c4f7187e227a156cc690e0504ce4ff89d9106904c6098813305591b564ff8835107219ba31fc1c7038610722efc47513862eaa2a5c4d10bbd13de619814f186913764fb8c5b18ce2bd2157c9fd01360d841a4423b93fe0b4c23c8492845f34f41538d3e82d727f415889ff05a6307423c823b055e05ac1c286d5045e0d3c0a7849313f2094c1a8894709920d043e1860309b90abe15889ff045e27f460e814f070a11e416984930a9623841578a970f3e106a249c9ff14e610c21c4c0e912b50d1e2e587fe8563251c1a082b10daa27ec6358aef068e055c4f9434793fa251c1a082b10daa27ec6358aef0c7e25cc401842f12f2396c4098d7b175208ec30180e91aca36941a78c1d029e0e144fc8d291a26024c1a883470b820d5c1af84c916f21f0c29383891006251c05181d703a6256c27b8bd687132b841a78d9116ae0e2469f89470682180c62d889d012a30cc61f889f0dfe23046228c5118ce31f446688cf11d21ab447780e9070a321405080a319222e343fb8ae315f6124c69a8bbf1a9630f46af8b3d1ae632342748d1b1a62351c6ae8d6f188638bc4848c61104a23844588b1f09221f6462a86a097af06e40ce8c61124620945f88bd713be100c5e944f7925e27ca049cae113b6024c5bc84f6812727f41b0809298d71b541a783850ff5319614482868dc711e4611423b86de27e2117c34f070a08ec11786d510751b6e1c2834f10761b565de89f889e32cbc70944dd8376152c62484910dc6137436a84f10db5318647088ae98bf21fc3834c5d89aa27ca621c34f1b2239c46c48d9d16fa14f45f68b531b32360c6bd87a51885315657b84569897224c49d4c4991c22a4a623c32514520c9a1c4c31b07122a5a59ecc450dfe313459e4c4391c22a5a1a7c33d07722a5a049c9fd06ee024c1a747b18f62170261dc9f9080e09541484c39819e032261bc9f9080e099c1484c318b960692617cae109ed2f866278c6317c10e1618b8385152d30b657d8d34984f1d1c6424c2580f20c72611c39505a628e2539ca73086d1af635d86bd083530764fb8603128e0d0260dc395142d06fe2a081bf15a513de57184f694231a841b78a10983303fc3184b2593f61fec5928786982b251c4904c1383f61cfc3344c118ec21ce45174c0b929e183a2ecc6430bb12abe46a8aaf11ad27764fb877113b93026027802b05052e7e1ab8b9e94270cd443d8a12980f13a463c8c8c980b030420e4c03811a066a600c60311b52ffe4fd852717ed1aae58086ab0a7e287425087ed1b5d13a658084e88a1b2c04286470796021c1a3fbcb010fed233658088cc89672c04259488d96022232280cb010a012fe64db8baa97ef27ec4ca878097eb261c5564bf38bd21eb20aac79d02aa27da509ca1308392fc641283e707c12fbe4e689d315592fb67038b591c26242c503877b1c4d027e0fa81d8807f027c01f884280b727dc3b886030a5e2a8a02cc05900b6066a5f5c05900ba0c72031c32700c60c72242c475090a20d2508c359057e0d4a475cd1b1a6e2fa44738d5f11d635cc4778d8709d636744808b7d1422281a5f4cd3715a12b0e2af87530e9925066b78d8911f213ac48089150c2e2b0c33b88990fe2389c7098b2f16fa36744a08be78eea35ea2fbcc7d0e061c642fb4be5889a11d4169814d08792f8e1f583e70f8d1abe60f86af18412f8637f8c7885d308641748840909f11244274bdf9602381c4348c79191a13a468d8d311a8e35746b78d831b322d4c5ac8e13121621b443f87071112223c449893b1bfa383c5ef470f8ee2180c3874bdf9c521fc43778617148219dc40485cf05571dec71140b19a7a34fc05882aa9623263c5884b29965227ea5eec4d108352f6e002841e97b3) (ReplayFast.packedGroup 6 0x27dc62d8847033a08bc37f84f709c623b43bc86d7194e223c56786e318ee35d46b888f31b1236744c78e5b1c0e20dc4da8d7b1b4a360c5be8bbd1b3214f46b28b531202224c5ac893b1881088620389f8831f27cc05487550ec2045c1ed8413029e07845ce81fb1786063c40d8819156a25bc265822105620ff44fc418f93f227cc08b80a90eaa053c1ed876103c2076c052875d173a2f0c24489f50c52028c0fd83d707a60f642098039138a14e44fb819d031e329a158c9f5056214e2110c40713f1063e110806f0ffe063c34689408443104c4f9811701521d540a783db0ec207845e1848913ea18a40fd85390ebe2d242dd898f07b60f5c1ec83d3007227d4314814f08260ac41b289a5135e088430c80cf0d05250663a86a08d1b033c22b4683964e1a1a244c40713f109b60fb80a103b102ae2688aee815327cc4a08629022e0f5c1e983d907b6104c4fc840700720ca44fc80ab022e0f64054826d098a02844fe426d93f209b44fe811707b60f5c1ec83d313f200e420380a913e62504314841301421a0c6098bf9095a0c04104860484db29c44fe40ab93fa09b408b8941015227cc1e983d907b6028405580a1022e0f6c1eb83d907a600e420389f30c52104c244868d136e180c5ea86688913045c1ec80a1098a0f6c1eb83d30072101c4f9841313ee07dc50e876d0cd109b64fe89f3128218a44848cb7122e045c1eb83d907a602a405084c504da0f6405084c5122e1222136ca9b131e252c136898512b22ce2538c3db07b20f4c0548941022e27cc05080ab080e0f6c1eb83d907a600e44f984130142304c50e81168157148c2da8981015607a44ec8b81106627da50ec629138a14e44fb869703ee19a236acd7b18951a0e05083d907b627dc598883319662e22244c98f129626144ac8c228153250408b89f30c520f5c1e983d907b6104c4fc840700720ca40548ba91036206455a87e113fa2a144a48bc310ee1a844e2843f13ee106c268815709c2214448b89090fba1a0c2dd87ad09122a6c32f86e30d261b5437e82b08153104c4f98117128218a44fc840707b60f5c1ec83d300720ca405489fc93b7184c5784329829e050419489f70a5e271243bc4d3079b16dc42840a997f6129404a8703187e27cc4ed8a67187a314c45e89410d2a27e42038c0d0ff21c3462782ad119a0f346428c910fee142c20981170c520f6c1eb83d907a600e45ce8bc3138a27dc62d8be10dfe2b8c5c68b7910de21dc2748b031a5234d4473887f0e0e34745f4884711da2b3c63b8d750fca344c444888f1ae2362447c8bbd1aca22546cf8da516fa14f4703892f131e188c3bd8663048a2a6c3bc8901015235ec3718d99188a128472d8c80938b26dc3b88603068214e21e6c941022e2e5c4f98bfb13b6299c61e89d9170227dc62d8af10d7e2cf434a89f9080e30343fc870d188a21b437f887709d234a42528095187e314c62782ad19261fdc5818d3515a2211c5318c771aea1f946898703117a233428588e711da0f6c1eb83d907a600e420986290eda12fc7038ae3171a2de45e1879b0a721c1c0ce88890ef21b5c44788f31ae236246ce869712122a6c6d28bbd0dc62df46b28e5b0a7a22544808d9916a62d6470983cd1276224c1228d7a8d2f1db40ab869712db1e7c53840a98a4e02a45e18579083e31945b6494193ea101c4fc47c18d9625b2054cacb06c202a413f468d93b22e02311c9f30c5224bc3464539897e27d420f84db0f8109164da86630c45045e4f983d707a60f641ed841313fe27f412287610eaa174453f814d173a02940f0815312820d9c427827f050e014c08e8033006a105c53682d30a72110c62b811703e2105244cce2911312506122876107b627cc3aa89ff029a07840fd89fd173a29fc1eb841315ae29b450b82d308a2112422189c5125e27dc630894113ea18a43018a770d0d25060a983d307b20fd40f88a1c8a9f02844a0425b85a6153a122c9ff029a27f44ff89f307ae0f4c1ec8a6d142e0b4c22889c5086224bc4fb89c318c2091420389f8848b27d431486030d1a198c20f89f90a4627dc4fe82d3150a320c12d82450ee21c1265ec1f103ce07822c1c7ad10a109b6291878704da160c3ef8b6c811f1b240474cbb8882258265cc9f311c6179c55782b5094502ae2c18c8316da07a405581da8baf02842eb4cb793e61a44269865e996b107c4b082bb0f8d32ce1b683570b7d298e69489f91a261f94531495786ce0d2229cc9ff08ea255c0b08430811f14e40474cb18aae148c3c34caf86ce16fa656c7b9159928ce0528a329957050456c4ca994b22c4420e4ca7925e2a6a588cd8f066a36423f4c81316210b3616687e9068228fc30a4acf9a5227e468e8d31159d201e4488806962b363c6c88a59162a1de2323c51d0c8d329622b818f031531863ca8c60994729145944781890e11e43be46a38f261e0234dc69b0d46107a650c7930ff5327e2b0809b0e72320a64ec75513e5326e270841a993331bc31f8c70992f1eb443884db192b2a2c2d84c8f85a610ea645c7ad0af927864ff82c713c13226220841e91d70d9c4754c8789821702641c85118ba315662a857c92932ea44a44c8196a62d646204c7f8d7226dc41b4c7589821f82632c35906c9315e63283509883384c1e64c1d98ea106a5f6c6b70c8d2f7e5cf8abe96af)))) (q (q (ReplayFast.packedGroup 6 0x2df42b9ce071be61dec2b94c8d8e1a21a243fc253069521be43786ff10fd320e1638b9a9903138433f4c7785721eb263ac9ab15e5319642b885511a1315e29b86568f8b1e943ca87c4988309841a84c2993ee26fc29d87710c062a8a612c7010cfd308e6a48c7697ab094c5204bcb85a627125d1c6b518f12e2e5de8d6494e329c44fe4b5f8f5a1f2c2bf468384821a0a5aec4db0b612d064ff89d902a52a264ec8b16865b2a241964b3f938626dc3f1c9ff05a6124a35ac71918b50f4635a8706879f386c70e86d707a20f3c3f149eb93d61a8229fc53d0a7d25fe4bf87c6963327fc0ac84928e072d4c5ac8e1312161dec3814b0196b2384a1e9c36f04a60f4a4e2c9c513f91ad650e887e882b1ad420a4aed9a2627e469487e504892bae6988a82866f1f8437f8c788667363c6c88333066e2822574c9ff08ea323a56bc6a10d4d299664887f692b32994271433986722562567c49f12452b3602b8b40959730a461e4a4f949e27fa564c257150d2a56221843c85b70b6c6124a8f80ea069a543c54515da103a541cd4718ed29c61298ac8896f12dc4b04a678ff21c32531c061010a2c8a528c9fd05a6290654189fc84c309844fe492592422a844924a3f93ee050c0708800945f1c3462740ef969e03bc2e54a1d8e1a21b2509c2bf0b221eea507c36f13f1272e6c78d9114b225624e2c37301420d32404c5cf0cef202433b49a188f2197a4cdcaf3124525be68e8d3092b3220450947878a4622043c3494b857e0d424a0cd311b06064e6a38c771add06460c88193063923fe5b986a091d72b3c63b4899945615d2447c9f904660a7c14c47e1989e1f82166c2cd13e91f8662c8b3f18c62ba23ddc327064608cc3dd479b991a13a2381ce270fe22b32024c04700911b6e11b82168d6f094c5cf8ad305091a5e2328443086d1a0e03185408cbf2d6c51c45ef925a2bcc33a89ad11ad174e3cd87068aeb29345af457392022cbc5078a068a3f028454a44f793fe2d6c50b44e38bde27f2081c9d90205105e6b88d83176629046cc44158c022d921eccb01081d00c64ca8bca805b00c401643d385a60d8404d8352865326844cd8a0a8563106c146c5370a3d0a1e4ec89b516310916444888e844326fc4fa8b5d1755077635a86b70835065e3ca88b082a727fc4ca8b8a822f16fc3608bba81871e3c3fd40a983b2030c0ed4033815227fc019856107b227f4353836f13f102a605483fd13f102a6054840713f102a601983d707a60f641ed841313e627d431480a90ac2157c19489fd190a2e740ec81fb13fa104c4f989f50c520ca44fc836f129223fc65785c10d4e1b0416a8e5b02a6271430185230a5e045c2e9826f0f0d054e3608d65195e27f44fc89491a522fec25280950e0630fc6068c1713e627d434a8c29187a314c45e84b316f230bc3fc870d189e0ab464887f70a1607ec209862906522b8c4fb8c5b0dfe07dc5f08b8d191a21bc274887f16061c1c69a8acf11ce2b4463b86ad108e35d46b78d8911f2045c29c8153023a31120a9c9f313ea1a546068bfb09ee1b046b289f313ea18a425f8da51c0e14e40ce822f0ef21b5c4478d9d112a2df46cc853d16a624045ac8e13091224ec44982451af50476293899506c9045e22085cd09aa0a0c2a0828d1086103c0658c34815327d42b08761151e1bb40ee81db13ee07ec0a78603145626dc25f861115ca0d0451f405393b2272a019c03307fa27e201ac95714d632ba019c033080e27e2019c0a91a260ac46428bfb094a025461f89f304421d746228c510aea2de46178a67187a31341568c910fee2bec38188bd0966233c2b98ba30ec2381c1e983d906ce0a1c08e8da513fa014c13f8b6d022e0f5c1ed841313ea303434a86290ff21c34434803307b223aa019cb8d0652187c0f081db18f6054c0528c8d006613a401a8d1b082e2fa469b8415108e239c62b829f0fca23b46948a63193231dc43f8d750e0e22244478d711b1223e45de82d30982359472d88951766367c2948b530a7a2d64709890b0912128462d8c59138a065c220845701961072250c4a10fd635ec3ba893a8913381c6fe82ab1c1e2262110c22113f10a264d987bc844302a44fe83d307b20d9c14389f316da2214441811707ae0f6c209840718ae0a244fa8caf0c520ca404d80a510a221dc2da85b9194e130434680e914ae27cc31489a5135e0882158c2b107fa27e2158c2b1080e27e2158c9f913ea27cc3aa8633022e276405489fd07a60f641b3828716da2214543841318ae0a245d48caf15e21db464f84bf0f5a1a5c484865f0d261bf44c786da80e701cc20e422193e6186452840a9815227f20c7c14d02822bac4fb40a987b2063c5d480a902920ac44a489f88153045c0c789f301521d543b083db03c2076c5ce81fb178627e440d881909962ea41eb83db0826101c3f089f50d4214e421f819d15de329c270822085630f5c35087e113f1088634680e90b85063e08b8221031e27e44f989f50c520f5c1e983d907b6104c01c8328831f27cc110818f01521d54642875d188a1d8408b83db03c228bc5ce81fb17862b8c5fd84a5012a30fc6288c0d182e27cc4fa8695185230f462682ad19221fdc5c68b790c16187c63d8c8d09d22c0c38188bd0966142c31483d707a60f641ed841313f234a401c8d35138a239c56884bf0a72) (q (ReplayFast.packedGroup 6 0x26cc2038ce700ce1ef420e82a3054212042368b75030901a603480c907320dbc06380ff0d42170427184c104f22dda033c40719ce0b042e5841d0086061c033882481ef172c0c340b786de011403d8201013a02da064c0f706de338c4ff822b131e2a4c0c880c9129a27da0c8c7550abe21dc62488e311ba25843d6852317860d8c4288885110619640c88ba906a106463be866f0ec6264c5de883a822f006415840f799c627644ff40ef89020df2064cce313fe2764418406980d227f2062c831110e1e040a78b4e813327fc35f899509d901a6203806914aa342a034cce313fe3444368814f1a1a343c418836f04562c744c788e311c223740778d0f0456338c4ff8b1d11ca34343e0898f1a22053c418806914821e0404c80c509222cca062c0c9018902666878ce313fe0264034898f06de101c1158b33092233dc4b240ef8eaa157c0fa87ad10ee26cc428896109aa134432c84410a462f0c1b1861315de1e0c442888300021df41f5866f114e1d8c4c9849112d21a8408b40c586de00f402184c1081e33ac0778ce9018a28ec0c8810d00ea03da548c143187116a62d78a910b5134466718d0d06de101c4438ba91a1609dc1a84d0f99c627dc6868830976b1d545da4d0d99c627644ff4d0b81fe0f8209ac1350839342601e87109a0f031c5c74b33925e229a3e0c9ff10262cca101c47f0406127206ac0cd01aa1f020d9c1b315a50ac620e8541007a0a720e2c549056107060e281c1083934163c583e09a072fec2574d019306106a10dc4d310a2086c3324cf7818a0a42671cce319ee33fc16989fc99ff11341ca8cfd829a10ca67bc9fd05a633da67cc5e711c622aa67bccf713fa099c35380c707561a8267bc9fd04ce33dc2af8755029a30fc67c836f06a133ee268885099f321dc1158367130225845494cf793fa099c5284a2788e22822185c30f06160a4246fca2719e512de46e88df096d33d6238837c99e7011c02285a699e327dc23b80e7033533be069841c993f327c4fb44af90ce2b2c2578bec99d3008c6744ce399c627f2675c5c719d533b667387bc99d71ef4674c0f10f75339e01e8ce5854a0b02619c3771865338e169817b13ee338c133855f0eaa21dc371892f06de2a6c1a883671785338e1338a508133010c04c4ce186de0d4a003c1b1000d29065d48a4099bf268c2f18b650a4e1d4c07485510345337663c87f69533236454c88d4999727dc4df8cca99b7238c15e87c696af26fc3b58cb31092307446888d904122d5a39dc73d0e76247234fc69f13ed14fe6088d871b3a14fa66cc9ff0d9626dc099472b8ef637cc703872b0ae635ec5be87751b392e9e6a5884696af17ec4708c908e33317c38c81be8a2314445ab470b974e27d2123c9f513ee180c5158615048e1c2a572c2630db527a64fb89b713ea180c3088ae51456091e12389e899af27f45cb86a7074e1a82575c6a1129129a64fc8d290fca2baa425c523109527a646b834113d2107a4a0cd1b128113f65348003193113ce27e84f299ab051c59c46b590061ad4274454f8a9e27f264bc183192d334e6cc852893c70b0c4f1453f96fa14fa640c9f50eda3202668cb031a691da66cd852887b31e2c1ec463b93ea1da431d84e1095911ee4da847b140d324e228898f14d931fe3c9878c8fcf27d43b689f70fce180c51589b70a5e15d261fc451131e10ca282c6030681137e26f850485b711e416d461d8586187261ec0470b51302e0f687f89783352c6084b9785a62e5a503c2c70c3918ae3b081fb03c117ce72e8c2b11e613ac4808a071c4e384c5978b7d1b3a36246b782d30c5635922eec6c70bba17cc2ec46b38d662b0a5cbc47508610cde6228c4d10d20cda5b7cd891b3910e61c7844d087106fe622861f18be2f5c58241bd837e06f45694b2995da333a2b1c1b702fa2ca2047c563011d23b670d88e51c391a6e60f869b18411a9e4fe836f0d4d212e20f855710951f0600b80131781057e0af8013181505ee3aa87c082eb05ec3668174919f2e5c4fe48cd872605245b7450b919a142a259c4b30a15185e46688ce89fb185c27e44df8c2e137a423c84711d930ae4238d749823211c6b94095812a30fa3fbcc930fed2fb66158c3c9387270c24389f69343051c4d049db93b2276a508c25314212f165e289f6972b2e544ff46f18de227f243fc87f13f92f565ea89fc8d2f1a5c4ff4be598fe27fa371c1470dc52f861c78be49447059c511494d828225323e6c2610f992f2e5e589fc8123146c5f6402d812200b25e4c14f18212e8e5e38bc893071b1c300898289b3011c26c449997461f8220bc417093121be5f087e08e0f21bc3834ccf96a622546cc4ccd89b616aa665c601164108864fa8769137e0882590c9f70a762c8253dc9bf0c0229ea2fac8e30bea2aba664c44d0865085e1168216933b22144ce4cc39cba330a582cb050e0d331e69a8d4a8c131d5c3a78674851f0a3c2f48608859b27d431e89f7137e1da451686370599331663c880297472e8c5f04cc39b1236745be853d047615ca3e2c55712c21f1420f4cc18c261fa265fc9d90fd1325e0ce8c968de30b1c26144e98de213a2659c53b137e2a742d6820f12c22abc46c85fb0f4a1eb25c5cd7117162252653cd89171635ba64fc479051108865268220992b14c44254c918f5a32543d74c8f9b3a) (ReplayFast.packedGroup 6 0x27f413386a69a6726dc41a4d2f93ee01ec6184d2d97520afc52989fa92f717ac497897a846b08d420e4d2b93ea251c25f4d2795f21b62420ca771081348e03389f2993f270c23a88d08c5b27cc316865c950b2a1464f45a5988e0c944fb807d0ed61692675c9ff073e2ba2674cc5d0b01289e1b8848a8f671194513451793fe17543d944a78a2e14ac2534ce793ee008400c81410f7d299e6178a6695ab2b544f94cc98482348a137ccc913fd092613782490e09337e264835084ff2eec115827e8e4b1bfc39289f6909706e40be81b7109517ce2f989fe96af0c545ab4bb7812a2fec252480b93f20a9c405480d93f20a9c40646bb99d627e2274c6bb19bd072652581c880d313a4034421b843627ca52ec6cb176d14260a38a5c8933142424c4a6f8a1229ba655c6bf19551ed63aa87b48da31b444fc4c838abe272206ac00f01a92e5e67389f8940f281c4ff461d8c3a27fa55bcb9713fd2a4664189fc8d671dac35945638372158a143c813050d13b64ff8835156e13b2369c6d313fd28061308ce8902b0e6454843eb87020faa257c75f140110e621c89fe811f2054047428d902a0a320afc00f02bd0cee19d8d8e85df12bc4f9406d80da0bba1f7c3ef13fd007600e801902693496011801f0269348e241831e828b27dc0a28c30822303a408886849a4318a43eb432b83f61dac0cd42f393f6088c19582f29a3f08cc6234d19946a286a68bc591188d013e14d804f052104a64fa8131025114564b0841f0f4a2a5a1efc51507bd116e0f5845a926b0a9c22e4839926a262c41c4ca585fe0c04549895f152d300e30c845c816702cc60141c9839207446524c778b261784456897b18ed2ece5d985289a2334444fc4bf593162fd268ac5e70945344634182410535341e148812301a2023435043919a0e0e42687c5411a05343662e865c980b04ac01b8c049a0727e414c8a1f053533fe497820090731d7c41c402b93f2006400d82a50f0600ac3884c7598ea2362656c7610eaa077a655c9d915510aae7038dfd0556383c7148cac8f6b1d84655433b9b22296419d45fd837206744a385fc8ad313842b487b499fb1afc4c8883487ff03fc1d083fe961327cc3ae8b0892d327f41338b2a825327d407f840703ea04a4095803d12d100de0958037024533de074812299e3340c4f94c31986227da676c5eb132222b2674c243052131ce4ff82d3163131a64ec8af08aab17842aa4bd793f20e043c48a1f053115ee42885810af601bc1b382ec965731cc4fe4b0f828203e4067895094cf30344fa89f317f61a545334b05938626e42184aeb93f20ff411c829094df12643cd4a619b362d4a05dc05701750bde0368b4d05ed1c0e6088d871b3a23bc5be853d1ade360c6cc87028e1b103c12b8af916ed0bbe4fd8b2b05dd1ad662684dd18d217da320c0e90c06066a305c5610b811266617889d182e2b2c627860b093201a2318caad177114b61de8aac89d3187c35a448798b62c121efc52d094d0a4e4fc829314c20a6209acc1f184227cc34a89f514de04d20bbc9ff0d962c3a0a9c6a1146a027a034cc2f113a305c56587f90e1a0cdc622861f09d22f5c401406780ce099c4fe40678c8201a4674806702ee0e5c1cc815315d627f20bbc069080e0f9c685406793fa0dbc6748cf1029e190441889f7080e07d4033848719d5019e67683df19ee190467484fb08a220c44fb81f506de33c40a7806907320e5c20386d119d611b424086a100ce18c40f581e702ee2b4c03282c10086209267bcced00d22ea41b78399072e1a842e04cf199d219043db836f106227dc24381f5080e05046754ced80d2101c1f38d0a99d726cc3688cec89df27dc07384ee93931db44e44ce980d20e5420380ff07ce0f82531c54100ea298c0d04c4995da224a619ce1309112a160a389f694a30dd4239882287d7090c14840c593fa1624619406993fa157c3208755140229444ff898f00d22a1427684fb154a053c4fb848719d221dc0fa89b3018a08cc3de82a509aa0faa062ca5113fe263c3208a85154a13b40a789f70eaa280427d8ce903ea26cc1b78069080e03143aa855f10ee001414f83ea926727fc4da84fa89ab1e5462443eb9266135413e828306c60faa499c55f0eaa214449980c887d70fac54d49338dfa24cc4724ce994a227fc4c78641150a2a944a689f688b7116c24a4ce386d60d4a542c7550abe29444ff8ba917aa21dc1b7892f1509045e3b586cb1769031641889f7022e0312542ca85153503162e5841d00ea0312572c2d115c930e603e85ae88d711ac0d14b8f80f233c2368c29f0da12c7649788e494a327f452883ab07522c725a7c6ad11dd2c7635086a694a3294458e89fd029a324c497875510ee0dbc1698a8504012c762b586a6950b157c3aa8a5586c60d42500c935133906be4fb814708ce06bc0d041bd853e0a940de496981b610721c8c391171d259635486af083d23962f388e30f8d149629286e6838307c450041bd838206f2320c64113f91b46119829a8c8319044ec89fe8c83276432083ab04ce0ea435086a68c83099c1b782d3150a1a9c1a8856b06ce1d5443b8bc305a633fc67e8451125e08022c1c79316850df61c08350840325844568c610c81064617488ac81931d542c1406980d2099c4fe40ab815615e2034c06913f9019e4fb81f50282))) (q (q (ReplayFast.packedGroup 6 0x1a8403e8537041210fc059841b13861eac46c8ba512c105ce4fe89fb058e028c052894f014213b40ea81d30ad60d441c085ad196616ac03e8537041221bc0cd81a5084605cc17648c1934631845f987c68597268c6308527115e0b2c33a8c91041a2584394890a90df03a40468b6513d521ae49789f28e6b27f44eb89d10e861d242768097124a3054209893910de028c05289d913fe253c4eb89d10e86028404b81d503a615ac03e8a8b0a7614dc39a87490ea6075c0e980470246166404686a100022d9c20d47358b5617145568999135622b42f48c9116c221ac074873490df1c0c2e28aad133222b42f589f28e6b11a439a81a48e0702840eb81d30ad616b42d883810be3011c683459996ca17c467b44ed93fa137612989f8895313b44ff4313882612a2155ca691add025e155809713fe0e6c1ce86a113f90c460d58598853f0a7c1528076812f025c05189fc812f025c0e982ab13fa0294189831086430cdc43786b318b50c4e4fc8813177a27ea188c9f904a627645ad831106b21f044fd431196b627640bb89f906de0d442608311062602ca181c36f06a213045a883110165025e04b80a313f9025e155809707360e7435089fc812f0aac4ff8e5b13fa029441280971c0e344c19086bf188a026c5bc8c2f0d9633c462d89f7167a369437f8e2f14261d143a38d7b0556074c4fc8bbd1aca0c0c69d892f13e50c0e45d8c5b1182026c5bc8c2f113a025462880a1171a13743fb850b1a5227e43f288e90d5a2bec69a8d4b06de27d42c9886d1006346c53483030e0530d64fc836f0607363c52c8bef01a20c0c1828bb581661a82509c1d303aa0aac190874514261b2c4fb89b3035627d44ad80e9011a251c640861300021a844fe4a13855627fc1cd839d0d4227f22b6cc9910050c8619089f288970dbc509432183a6075415589fd014602945ad8bb5064200844ff89d9190627d44fc836f04662fba190c9fd014a0aac0518b5b13fe276464189f502f6074c0ea81d7104a2ed461a808d0d4200a426080c701a20c8400c89f906de1504681432193ee27fc4ec841d00ea112c3db89c303420214190444b93f615b42c8844b13860c8261ac9ff13b2320c0bd89f712b630d420980370b9530d64ff892f0c952fbe4fc82531a1d2efe1b78b73188e270c2c887b713f52ed64ff89d913e605ec64189b313e92e3e602895a95ff18cc5da402981b200a42074ab98c7a251c48e42ab855627e412989fc944b0f9c01c49a18f56234a155c2ab13f126361f3840707c125ce6748c5485570aac5de89fa92430f9c01983e0921716d44328c9480631d4c4ec8a5d103200c2478c20d10a11b6e1b789f885570aac4f989fd014a028c36d817b13ee1bce16989a08db7075450b46ab88261aea155cbbf16f230bc44e89fd01422e345718cf1012a314c4ff89f302f613745fd8ad518b621bc3fb89f711e232ac37f8c4510da200c5818695014a028c15589fd002e1bcc4fc42ab881e2c3c60685d31a3a2fa43b6892103ae075434680e9175e23ac61587550ad621dc3198d2b0ef2002c45e850b1a6e239c42388f313f2033c4a38e0713b2369472d8aed194e2e2c6ce8d9916fa2d4c29e86ab16b238bc7098bf112160aac019893b04521b6c6b28341112626d46bd46db84a6075c0ea809b0f5a029c10f86a108ae254406b89f509b6107c22085230a8227cc3aa86da924327f44ff89f302f627dc0eb81d50d4a1bcc4fc48f193ea27f44ff89f302f627dc4fc8b0f0de522c61b783508de7029426083bb0d4103360668c348db71f7c674898c8d93149c58346a5819e2bfa342c53713ee1dac4df86c90e11164e6078b7915c6227a2c5c41305811516121824117f114b65c789f6877b2d6c20785450777087c36d42b788ea162a118c4750d49084e4fa841f14ee084c342420b9752082c5ea89f8841727f4105825313f1082e4fe8ba90416182c1b789f8841727f45d4820b09920d441b789f8841720646a1881b0416230c4b985eb098e149c4e984cb125e24843ed89910af22d242688a25056e1eb43ca88b1077614b2105c81913fa2ea41308231179e082c0f989f906de3512118c26117520abc4fe8261175208c45d4826113fa13241a8836f13f108c6118860b06de27e2118c75d0462149c43b85eb098e206440d84cb125e26442bc8b49178607cc51282b7083e1e5445883bd11e22fba118c26113fa2ea42f589f906de0d441188d4713ee131c37987b70b2615843d8459384c22ea44fe8819103627e41b783510462351c4fb8a4106ce15e42688ab8846327f41b388191036132c2f58593144a08c40f983610af1351e4fe82611752350c49788191036132c4fc836f1246231445b87b719da1ec405180a51341131605084c49a8b0d441b083670af1350e4fe8d4306c21d741b385270aee1344577867113ea17ac4c88819179e154440d862f179e289420a80e913ee07d40a0895a9a872ea44fe825d06a20dbc4fc4d4186de27e24a9c9530ca1154e4fa84db0d22154a528c1f9080629423bfc9ff138626fc3bf815913ed14ce299886510b9287e4fa812b143e04b2644c6a9191204d269ec6291a77251c49146b1978e1ac44f948f793461c5c43c88f708d106464f985eb125e25ec2658190954727dc4e186031545091e4fb89bf048d13b64c884ec880b0fd42028a089a73) (ReplayFast.packedGroup 6 0x1fdc28580b110da200c5818167108e17cc2e988ea852f0a145e38c5d0c99049e3d689f906b21504111828513e631743aa857a80af028c052894f03aa11ec3c580a1000e075c0e9856b083a000c20c86a10052034402b80e913f200f405d84150642235a02bc56b03a607540eb80070142028c052894f0f1611ec20c86a101a200a400183df082a0c8409e8aaf0bea17fc20f89f9143e279402b8bd68177104c4a3812701760a5a190c0a10ad60c844b044158e821d0c20a4419800610fc04683df027a258419087410e8610561468922864327941c08a9113f104f61ef800311b22abc3d589f9082a287c09e89f30eaa24bc3198665124632e426887470e860c8420d44158eda31b433d8c9087bf104c4a3803686071e9447085fd11b2104c01b42cd89220d6414f89f3050a24bc68642b593fa02244fd80a5058a0ad41b789f8859727cc49784d10c590ad64fc8b9b13f50a3e2fe8b6101d2287a146c92f13e5091e57988048443026c4fe417988260a6a058c9f91a5202c4474416793f234a40588cc6800f27d431e800713fa029405183a1129e27fc4ec8d3b125e27ca003c9fd13ea025c4a38c6d0c7a05cc62288bb176e314445e81d503a615ac0e780a50146026c0508b79185e1db45338c970e6633c435a83370fee142c00387470e7a27644e889d7048e36944ff8e5d0f16059c71786ff13ea251c6368e070c7a1dec6f985b50b7216ec3d685c5044217f45578c5b138626ac23d886d0c822bcc4fd8d65100631846898b0313822d443b2416793f2059c42b83de82cf17f420f836f02ce27644ff89810a46242c1b381b109ba0d442c484270829059e54889fa800f02842b589f50eda325c05180a5128e31b431e82ed000e0284176856b13ea1db464b80a3128e10fc2ff86a100522abc4fc80eb12c20dbc4f28351111618241b14007800e059c29b81790e72145c3c5832106760a3a0bcc17902ce028c05289470c7a15ac4ed89ff0f16248c49789f2800f02841768173188a22ec5db8c51117a026c5bc8c2f19e21ad453383370fee142c2b589f50eda325c05180a5012e251c636863d03aa073c00389f905da27d44a38c6d0eda325c399863d188a1e2c717891d124634a468987e515f623a469a82cd0dfe0c0c13089f518da1ccc39c828d085a26d44b3816b083e0d8c165428d988a1bfc1468d1b100621b415a8c5a86072bc43a78303051a346c401886d18b632cc301888b0bdd0b364fa894713ee180c166400793fe26d43f385fd1922107c3d684e113ca145c2ea841b11161ce427d80010f5611444c586a111b2234404486750cd6001a20ac08903150f7e42d85ac867716ec44585ac851f1d3c304828e86431e9420f87ad034a0f7a003c00703150c0e3f489fb06de2a42165c36f06a10ad637d8636851b27e43f28d4b108e34a46d289fd1cba37cc5348d3118560a32155c047082619f4091428f98ea248a146c8f3194e13ac661872b14610a2e68d82aa83e717ac333417382e61afc4ff81f307560ea435089fc83e7025c4f985eb02e61afc4ff87450e8e29cc3a8892f04c207cc49186bd05fe2d0c45589a311c623844a387ad051907163b68c9682e727f405280a302e61e2c4ff8991136a04ca0b9c173125e27ca0d2c84d109216b20b9c09702e612a44fe856b03aa13b40508aa9014602944a781a5038a27ec163835906a20e04146828b0e820a3c24f428b89da05cc4fe80a11552025c254856b03a607540eb809b014602944a781a5038a0a344fd82c706b20d441c087530d66247c4918413051616a402382090b321f3420d87cf0a3610642c0820d09b10a3e29b85ac851727e44fd8359058e026c276875303ae07540e9856b00fa14dc145843f16ce106a145c6a1018e0a2c5b3886e8517048c0cd828b08460a1462e857a851b27f44fd82c706b20d441c0809b16f230bc44e8095001602845c68cf118a622f42c98c4f055a344c30b8d67014602944a789f51c5e369404b8df303ae07540e9856b00021a84046828d0d660c8449189f91a521fdc2098303143e1f944748afb006e048c3568d35008e352c2d78c1100fa361c5b180b311f2030421584eb06763974647428d8c6627ca0e2c0a1012e0bb404d87530ad60a344178851110a220c14781c50cea1d8c56182cb0f26127a0e2c9a3051a1f1c45785e30f26071424f81f3123d0a3e49789f2834b0bb455485b50b6e16e42dd81a512c2268c460892d12522bcc27a89ab08d21c5c39687ad0f8a15345b0880b051e123440741a5834a24bc4f941a585da16dc2da8961056a267c45681a517e50ad62db85b512c210542db85b512c227ec4fe87a5034a11444c8899913fe2ab41638939056a10da20ac7ad0bd222b44cc8aad100a18cc4f942ed93761dbc4a18806856b270c46c41a592f627ca0b9c9fd0146029404b81d513b227444eb89ff129e21ac39a890d02e6171446089fb058e06943d288d9138627b44bd89f2834b17144608aaf0b7616dc3d685e9056a22b4455899905fe2ab422e880d0f32123c407417390d61cd44fe89d913fe275c4e887430e92028404d8753012e07540e9856b02e60a344178851110607cc16582ff0836332c20a847909d105ce4358735121a27f405180a513b227fc4a787430e920284276875303a615ac4fd82c706b20d440b98381018e27942d68cb30b56)) (q (ReplayFast.packedGroup 6 0x28436381950a92070c0e385b903aa001c3658817160a30fc559853b06761d1c55b82ed11c22d846308af30dd211a20cac56b03aa001c058873f13f627f4050809b0e72086c2b581d5000e02c44fd89fd0142026c3c981950176155c64987fa84372d140e18c9314890736248865c838f21440e689e683871eb464881cd10a106564fd8c93148905ce00381d50d9627fc2278a6c82cf17ec09ec8e311a502c605889f702ce04f40ea8007016227dc29d876b13fa05cc38486cb156d04f62fd813d016227dc29d876b137e17ec38282bd02de1c2439c86850595062638d871f15e6336a0b9c1d5000e02c44fe89f713722ada0b3c5dd13ed04f64fb88e30d0a26fc4d0841a824f27d407180bd881a048a058c9f913fa094c058809711c611140db818303aa073c05e892f13e502f64f9864d163a179c67c8ced18ba27ec56e822b06b2114414f8284816327f44ff800703aa096a041c04701d219ec5964081830a30140c5407f8ed632ca003c00700fe27ec5de89f880ff27fc4ec8813131e24ca02fc9f90a8210346848234800f001c4fe4057811a048a003c9f302e6075403f847b089e073c0eb80570046006c0e980bd0eaa01fc0e781d7012e05cc00380570102028c052894f014208840ea81d30ad6017c058832112c21dbc3b18083130102f615a818b0c7e172c06080bd13ee1dac29d87050c06287c4fc4083910604f203fc1cf03ae025c0b9800700ae020405180a5129e028411081d503a615ac4fd805f00fe27cc0588961024e26040e188830312073c2b581d503ae025c0b980070442028c052894f00ae27ec0e980a100be27cc22280b111c2032426881270386022405c86a1010600040b341898316108c2e3876b153a1c74448813c82cf023c68040b18102008c00d84450f8e124405887c70bc21114228842318c222bc2e380c90f26023c5ee40b1831618fc2e580c1010a27dc20f89bf051e27e2040c92f13e501fe3aa89f280bf11140ce805f0e821cdc10d405f9922083406489f280af088405180a5129e1e2c717856b00ae27ec02f807f13ee316c04080b10e821cdc10d40b18ad608840508005017616dc0c1817316f22b8c5c680210eea025c3bd8e071be6324464b820d0422303c2c980c910a230845fe873d0fd2369405840818442017c002802100ae27ec003856b0102107c3d6852313f227cc3aa8bc319d20d9c2a08253050a03b41b78bee817716dc0c1873f0e7223c464840858a46242a041c1d503a6256a040c9fb012e2c744f9407f80be0014010805713f6088405080a50146253c003856b137e062403f856b0442028402b89fb00be1dac00281831922083406489f280ff258420f85fb11a601fc4fc836f10aa020202fc05713f6028405180a5129e0884003809703ae074c2b5805f083a020c0c489bf02ce000c20f8b1d13e5020e02b805f083a000c05180a5129e02843c58007012e075c0ea81d30ad6071c05d808308f227da041c1a301d20234350802901a2020c20a88d7010a25820c4c53b0ed60cec4df8a9d0a46242c55587230702224438e804713f22bcc09e8bef0a82094c121818882cf059c5b041898e22104c46c413d8c1219d44c083dd133902ee4fb800313f6253c3c581b1024e0624146819506060f7c09e85f501750a364fb89fb05a627020c4c003051a31840c440bb8176107a0e3c9f700ae017c20e800313f6028c052894f0f16025c4e181c703620b4c4e08297138213544f94297851a06220e3c9c3083a000c05080a3000e075c0ea81d30ad6068c074808d0d4200a40688083155e258420a8084831327cc58e80bb0401049e47088e312c202ee3d68531109502164f289f90a822f5a041c9f9007a02ea02fc00703a6006402f89bf150902064fc80a10146001c0eb81d30ad61dac29d860d196633cc1558413011a00a4683407f8eda251c64b8a5680bf017c00c800703a62a1405180a5129e27e45b0844113f6001c0eb81d30ad61dac29d808111c62abc4698413128e2154679812300fe090c4fc836f052102062b580a10a761dac19d80a30442001c0eb81d3083e1eb46488c97041e083444888510c122abc20982ab0e0601fe046802880bf05cc3fa8d6513f631141108b79185e227404a8c5101422e3467886b5189a025c05180a5129e1dec3c58e2f1c0e22ec45e8df31a26185c02f81ad038e021403f808313ee316459d876b0c06318c34f859318f21d1c365886d0fee39744018afb1b4a346c69b8be911ce211c60887ed14d1017e074844113f602840b9809703aa074c2b581cf031207544fd80e90032074c037805f010230c4093892f13e5049e2fd808f014214ec3b581cf0ad6075404b81730882049c05180a5129e17ec050876b0f16025c2b5849101121f1c35088e1116e22fc00080d1052e24941048c1c852f1eb464887af0b620e0403e82d30649049e0c28451084e318420f87ad1922083410789f90f42049a0c4c189031a11442118491011215340d186a10ed6023c2fd86010002107c64884d70835049e1c080c784a60d4202bc17303aa073c22782c700ae061404486a1018e0d6417b4057814602944a781d508f6075c0e98057000a2d840b3841c80af27e412989f900ae0b1c22782210ad6049c1ac82230a820a5a0b3c0e9060502c637f8c45117630bc44e809518a222f467886b5066e) (ReplayFast.packedGroup 6 0x238c4ec8413116e02f404682b313fa10ac4fc89f5000e075c0ea81d30ad6029405180a106de13043508a371a0e03443d68047007a169406087af060e27dc4d9873f177d0ace05e808d13f2104c47088e3000e075c0e9856b13fa028c050836f0d4228dc6838b730f5a011c61c40c193f2075c0e9856b014602841b78a370be22c2a05ec8dd13fa074c0eb8313082604ac1ef89f50556250c4ec800703aa15ac0e782bd085609641654083844627d410a81d703a6020c4fe80a1018227f411189f503aa074c4e189b713f20dbc12980bd08261aea05ec9f9136e27dc4d789a5138627f40508083044627d44ec821503ae07540e9856b11aa0e841e280bd09de011c171897d134e16ec3a0899a8183234c46d83bf07820f1449c894305560f7c15e408393fa0c0c10a822305ba0b94003809703ae07540e9856b014227e407489f513b2287c17b89f70386256c060832112460f5c0418037180a0b8c22580050b6e16d44fd841f05661f1a190c63313e50c0e49789f285ef0dbc4fa828115321dac1e188df01790b9607489f503ae074c209893912860c4c46282ab07be27f415ec56b03aa074c0eb89d9000e096417289f906de04ac3b5825313ee070c4ad80c1180a1eec11982bc85cb169c03e819b02f627ca171c5ab0b5e01f41954259885a0b5c12c42dd81d2088c4fa89d9042a001c0eb81d503a615ac0e789c308560f0446c84131272250c18982ab07be04ac4fe825905ae0b2e4fc836f13b2270c67e82cb084a1edc09989fb17ea2c2c4fb89b300ee164468f42cb93f20dbc39f86cb0b4e094c4fb81c312b626cc03e85cb04660c9415ecacd0535096627d851317ea1cfc2d5422393fa251c10a800703a615ac050822304b2028c0528215000e07540e9856b07820b2c4fc4259853e2fe446888d5138623843d6865700fa27e411fcb731769088e05180a513b2085400381d503a615ac301822307420f0455c826101be27e2111c0a10ad6074c0ea8097042a1db404d89f90c0627dc074895b0356070c111823f0b6a27cc4ec892f0eaa34f45a48ce907aa0d9c3c142238ad61db4438822309c2180c4fb8953128e18f44ec8961152e270c4d287010cae16e42dd8af3124e27cc4e48ca50e5d088e30189f70f0a169c4b0870113862a5a10ac007012e075c0ea81d30ad6088c4fa863d128e0af416e829f17f227dc4fe80a5014602843b6895305ee03a412c845713e6124458d85ed125e19ac34987850b562fd410a42598bfe1db44fe840f0982000412c82e30ad235044fc861308360d4457282370fa60b9462342f793fa026c11189f5014215ac3b68871012e0af416e8947053e18f400388d111aa3204343867f138623844b089f90f5a08fc32b807d0a562dcc350843f083627cc4ec856b02061d544e482ff0812257c32c42e585ca27ea171c5ff10e21c044e18a9711c225843d7852b19350b7611189f5128e07544ff829705a627f215ec1d505ba27e415e898f177a27ea15ec22313ea27e44ec82bd059a27f216ecab713f90b3600381d503a615ac05280a30597276412980df170227ca06fc36f0eda27dc67380df0596269c02385410b450b2e3ce8afc857b1f0c24242b588ea2cda118c23113fd0a7e47185f911a90a5e4ff8b0d086227dc3018c9e8447088c4fe428f92c212dc666428d8826101c325428b93c627fa140c2bf05a60b5c4fd828113fd088e11189f285032764527425b938611e441a4223813627e41b7809703aa074c2b5822113f60afc5cd422184a61d54497836f1a46324c43b820106c60d4416982d713fe3364369864b13861aaa0e3c5e11159070e4ad81ad13ed032e12d89fe8177260454d4007800e2ef44fc40b193f2094c4a880cb13e624bc16681cd053e088c62e828100ee2e8c01e836f0e2101fe6948b031a6a239c56886ad1822361c47c84eb120236745be8b2f1c26389c3f886ef09be19dc2e78e231c1e37ec5a98d990516360a003c0b1033a27ec2b589fd0136028405d8cbf00fe27dc04d80a10162067400389fb0ad602ec5bf81d504b502c605880a113f902c64fd80b10aae01fc4fb800703aa15ac4fe809b038627ec64989fb148a204c16e41c3883e070c39f874316fe1fa412d41c393f6148c4fe89f906de094c64981c713f627f440b883b0f2608844ec87e919821ce40e1422193ee096c4ff41c786a20d9c5e189f2834b11441718a4483331a1c2f68b2682e72f1c493408f969627da03fc9fd044227ec0b980b1000e07542b581cf014a028c04d80a1011e14ec03f819913f206943d68bb91926071c14789fb034a1eb41b78b7f0ed610fc665860114f628dc2c481b106a20d9c4178ca3041a15fc037828d0bb10a3e20d884519410a36248818c838f14ec3d68bb911221dac19d820709ae070c104841f0e7a1d3c3ab884b0e46282c49c8929124d06964fd8c93148906663b589fb1922324c522407f82e602840ea8007044227ec40b881308622c140cc8097187e1dac04d80b103ae074c2b589f900fe08844fd800703aa204c55b407f80fe17f45d587ad034901fe4fa828d008e2cb4408876b011e0aac03f8b571092163c39d81c718390a3664884d513e506660748199164102f605e89f48443075400389fd13c205ec4f9421b8c0627d415588d8832b0e045484173812e15ac058873f0e7205cc4fd89fd0136))))) (q (q (q (ReplayFast.packedGroup 6 0xafc68b412393b229ca081c36f0da103061b78bee80af27fc4fa80370486075c02b80c113fa0294051878b13f2101c133836f07c20d44139829a818327fc16989fc80af27fc02b82d313f9015e02b8bbd13f1015e4fe89fb13fe030423c80971382015c209856b013627cc3aa892f10ee2494100826105662952060cd13176e002c4fd80c1171a07b46788c53117a359404b8e2f047e381c72e877b13ea00dc12180071af637cc0ea856b039e27dc62c876b18ce2a742fb861713fa026c2c987e10fee2bec4f98755163a24bc43b820112c21de420f8da508a2268c3e380050eca311424889f910da06141b7856d00362fba060c0a113f9015e02b828b13f627d404b81d503a615ac4fc80c1013627f2060c9fd044227ca02bc05713f62ef44fc405780ae2ef44fc4057847e39744ff81d500ae27fc01b8423018222d44fe89f301061d0c1598102818327f42288097018227cc49781c68183114404b809b0142048c14780010ad60aac4f94057886e11e44fe89f71aca026c0508b79171a30bc2c98cf10fc2025c02b8b1d13e5015e5db809b16f230bc6788c5301422e342c98c4f055a1fdc6898afb001622f42858e2f006e001c6bd80971be6015c0ce831b0ef234a469f8d3511d2352c3568c1111de361c6ce85030ae636945be40578ad602843b581d703a61eb43d780c1008e015a155c75515262c7426a887701921eb420f84d10a462f0c20d88290a56159c39f85ac824727fc2118451012e075c0ea81d30ad60234091804713fa028417189f30b6a16dc67f428f8d4227f211fc9ff03aa088c1d383a50d4227f2111cab713f9086e5c880270b41085664e8c6881bf27e412986cb0f86037a0b3c26706de04f44fd82bf06aa0d441ad8bd2827b263c26a89f28263001c0e9823e825b19bc5058987130900de01b89fc8257104c1df88d8817b03a41e288d280c3251c6004037844600dc4ff821503ae07540e9856b014a028c050894f051e04b420989f906de086c095806101d2023409e80290f5a341c02380bc80c304ac01b81d513fe001c169821b025a27e41b7856b03a6085411180a1014602944a7828f13ea075c15583df017a1eb4222816713ee256c0cd87bb00c20c145f7412b843604b4209856b03a6075410a803713fe088c05080a3014a253c14781d7000a238446980e902561dac19589f712b601d4602412b83a604b420981d70ad6075404b8007042a00dc4ff82230142028c052894f051e238446980e9025627d415589f905a6086c21b845104a633d41b785a700fa2c8c09889fb09aa27ca10dc12d0826074c01b89ff13f2250c2b581d5012e085411180a1014602944a7828f03ae073c211847913ee059c15e800511c2234c074821b12fa2c2c2dd82dd0f2a0b2c2488af50f8e265c57942cb810223dc16542dd977a27ea165caf311810af63b5841313ea02840eb81d30ad61eb43d780c1011a0aaa096c56b03a6075410a803713fe088c05080a3014a253c04d828f13ea1e2c16981d711b2234447188e101d21eb4096842308e211e44fb876b05ee2c2c36d89f9041a094c50f82bd13f604c41658367104d0b2e62082f10e762eb2096c09b04460854051803713fe02944a788d911c623843d688d101d215ac0e981d5000e028414789f50f160b4c0eb843705c6011c096812305ba01f42ce819b0db60bdc19189f9041a104415e82cb13f50b762b588e311c21eb405085ad0e86020c4f9413182620d6c1a842cb888e04c215ec0c913e50a3e4a38bab152e23444fb88e311c211e43d687010cad088e01b89ff042a025c0ea856b13fa0294051809b0142253c3c58223051e0dbc4fc428f93fe0b4c4e18437057a0a3c1f882ca851f0b74181873d13a21db4438894708a2260414788d50bf2107c26a89f28607251c04189f2857b281c4fd422393fa029401b89ff042a028c3c589c313ea088c3a1876b057a0c0c0ea81d3082627e412986ba8607020c4f9422393fa088c1b789f8844727f410a803713fe075416989c3086e114404d80a1012e15ac08189f3125e1d5454988ad0bce178430e89fb09aa21dc06487930f5a107c268822285ef2a74172c96115310b761b3835104a627e2165c947010627ca15ec36f13f10ace1b789f88447106c29585ac8207026c050800703a615ac47188e10f5e1eb42d6807d063a034435080b3153a25844fc820d177a27ec06489f2810724bc2ed4037806e020c45989c311c2238c1118215020627e44fe826103ae074c1b787ad017a011c68383d704b227ca05ec0a1000e07542b582e30b5e023405e4103806e020c459810313e502f603e88fe806f08541118083017a00dc08189f2806f00dc4fe4259925e192a01bc9f9044627d45de89fb006e019c4f94037842a088c041803713f22ef44fd8c0f176e026c5bc8c2f19e2314c47188e10b9202845c689f5113e313c156800b117a1eb405180a51a26098405e89d903aa074c2b58e2f04b2396c4188cfd000e27e45de8d651b4a0dbc3f28d29012e1dec6bd8df303aa074c62288690d7626cc61a84f9077e381a12cc94f11a203a412c873f0d9629d42d64259931e27644c28315103627cc4978ace806f08541118083017a23741e088d101d227f44f980a10ca2276421589f5000e075c0ea81d30ad6073c497864b07ae04ac0918037008e096416540bd91c2) (q (ReplayFast.packedGroup 6 0x1241d6806713e5018e1928ba9057e29f4369404b88c2012a02bc9f7003606ac02b8c30804f27f4013875513e5009e0318027125e27ca013c98f014a276401b838103aa074c12980b306ce009a059c56b013602cc43b89f28167026c2b58097017627ca031cbbd13f5015e05c818b05ce0632013c3511752130458b808d13ee26244ad81ab0a820a6a00bc1d5002e015c4ec802680af005c0ea89d9156e27f2013c9ff00220e9c031401780ae009a008c017002227fc1d280fa804f075405980270d4227f2059c9ff00c60e9c55b89fc80c71a844fe402783a6075c0138007006e0e040ea89f5024e00f4071840d13e618cc08b89b313fa094c11a8bbd0b0a27ec140883108ea3442013c027128e18f40b9402781660ff40318027048200dc1c081d503a615ac130804f0536035c0728b8113e503964fb87bf0906039407a83ca81af1a844fe40b3928e020c4f94063800e090401b838107822fac06b8947010627ca013c0370702001c4ff8063077e009a031c1d5156e27f202bc037070227f4131800705a20294051824100ae0e941c883c113fe018c19380b3128e09644f940b3806e0e040eb81d503a602ca02bc9fd006e098c00382d103ae07540e98ae5156e0a3c02b89fd03aa2adc0eb8ae5006e0e0413182d106a2251c135405780ae120c4fb817b13e5015e20682410702018c076805705610a3e4fe81d5156e075c4fa8263128e2b9401b838105a20d44135c277007209644f9424b93e61344332423f93f60b3c4aa422391ce34a469a40f1985e1fe2076c0ed01e20c9a10acc171595071e4ff82c7086d066e2e184ad071103164fe896905be03120b3c9f50ece186a060c9f90042008c0604137871e29e2098c1ef03f22822096c14f0d960782075c2551449037e348850681bb319c63e40d98ece1ddc505402793f2090423a8beb004d00a63b884b0804f0e9c4a78029004e0a4206bc9f907462e441358027097902ce4fc824113ea340c20680f3009e107402bc9f5004603744f9817b171d00de01b805701ae27fc2b580d901661db42da8a9d0cae01f44ea89f9026227f206cc03701ae015c0ea856b13fa028406589f70eda2a7201bc037014227f2059c0a113f900de06b805703aa15ac3b6887102ce015c2b5876d10e2037c06b89ff006e001c04b81d503a603641d380b30eda21c44b0843f13fe090c30180ef138626b44de80eb0e7a27444fe82d313da04b449488af062e188c20f412d8c6201f4324831c81d7251c3b6863d1572248c180892d125218c45568535193616aa059c9f708f202cc4d3804713f227fc4fb824313fa0b4c6a08253025903660cd813700ae15ac3b6887101be18f406b89ff006e090c00380eb01b20e944a389610c0603bc4e189ad137a071c4fe89d101ae075421b845100ae15ac3b68871012e25844a380370486001c4fc836f11fe2e6c03e89fb0c0e18c402389290532318465a8934838f248c49689290c6201f418e89f906de27f20cdc6a113f9059e111896113fa05164ff80cb05a627dc2188603138603ba09bc0570ad61db443880d713fe00dc1218007012e07540e989f7026e03ac06c89fd13f20dbc47e8047025904de35089fc825b04b414c40df81ae27fc06f83a907561a844fe412d93fe11e421b845114c611144f9841f09aa27fc4fb84790c3a27ea06fc0d713fe015c0ea856b01be27f405080cb05a627dc218876d0c062a744e1887112c203be4a388d681bf075411180d781be035c02b89fd0eda00dc12181d503a615ac31e89f906de251c07789c3136e232c4fb812d09c21cbc4f9412d8cfe269c09b8c3681df015c077894713fa18f44fc825306de028406f80d7006e090c0ea81d30ad6051420387e7025a015c06b816709c21cbc4f9416780ae03bc4a389fd012e27e4129836f0142037c2b5876d10e200dc12181d503a6181c3c2807d14ae03a430185f912b627dc3d78481000a30c402783f302cd04b609684e10e5e27ca0a2c76d10e20a4402780470c0e1e1403e8a5701d2180c2ff85f9186200143e841378232066a096c76d184a181a077c0570ad603bc3e1821481df27f402b82cd13f1037e02b894704b227ca06bc0370602015c0e380370f3e15ac0e981d5012e001c02b89fd014a028c05080010d42035c18483010486037c4648bc70c7a051206fc9d90c7a27e4133836f12a61db43a687570e9e037c0238291186e104c4f4813701de16ec3d6812d0d32092a077c65700fa03ba06fc5ab0f5e16ec2fc80df0259071e4ec8ab8828b276449340ef958e0c744fd82d3110d037e49f86990d15035e17e8309060200043b6887104861d1c3a286cb13ee037c3cf8ab913f20dbc13380d7008e269c2d587af088a08fc027818513f6263c3c087fb063e0cd42a340d793f2099c1b789f710e20a4c1488c37038e195c03e80ef0882223c152854101ae051211fc407038d03be209896101de107a0e3c4130b6a1eb44b080ef8496293415d895f1151015e02b80ef13ee05ec4f94129930627ca091c6af191103be07789f913e6015c4fa80370602048c0338bbd13f503be4fe80a1013627e4003836f13e6025c02b89f5006e090c0ea81d30ad62764319892f02f6094c1468d03009e03bc0e3836f13ea019c4fd82bf188e0d44079832f06b604a20e3c923118e22d428789b3030a27ec4c782aa830b) (ReplayFast.packedGroup 6 0x22f401b41458dca1b842d94037806e12ca09ec25d0f4d04ce0f6889c81bb27dc62d86ff01b904b629d89bf0e1d04ae38a8084824f02540058c53117904964ec8176823f136c5d8411b823e0a4203fc07f13f103561b480bb88ca2a52049c61f024901fe4fe83d313fa094c1b78ba90c162de45fd84a5012a002c5d489fd04a6024c1778c53117a1f94409836f13e625d46d28d7b103620645e58b8d02562ef45718ad5002e028c0528d65189e3214105814d055a3114532850b00fe113415b86f3077a31640968e2f1a52132c49780ba80ff206c4f9881912f227f45d4812b014a028c129836f06a20d9c5e18ab5099601fc40c89f31036132c55a8a7f09a22bbc21f83bd125e17844568b9305d101fe497807f0bc231dc599882b0afd01fe5778ba91032206c409897513e604ac4fe836f04a6182c5ea8017190a2de45fd80a115c62e3456a809305de0d441b3820b066e1e6c252809518a6313c156800b117a29942858bc3177a35946bd8ab51b4a132c497812d1186248c10484131a2601fc120829b054e194c10040bb924634ec20989f51a261b445cb80f901aa3264654812680ff24bc4918e2f107237cc703877b0176046c4a1807f0eb618e2096c9fd13f20dbc5d4825306a2053409580a5014604b44fc810515ee0f6411b827107b60a6a096c9fd1752206440d89f313f204ac1b782530c1625e45ea80a3014a1e2c00b835106ce2ad4099827713f227cc5d48819103604ac4fe836f04a6182c5ea8351014602943c5836712e22ad41ec8921087e2bbc2688033125e0f84265827317420a6c24d82430482244446c88d1057223840748b5f08ae20ac096413380720f842658413080e27d409986e313ee1dc44f441339786135449785390c5602ea096c491114d04ae4fe836f0699049e57d82230d5a23bc69a8d4b0a7d049638c8486823724ac402411993f60afc179411793f6263c3c9824e81f711fc24540bb90ee02ea07ac14f02822ac44fb40f38a7a2d644808c3281db27e4154829a81cb27fc169843681c7004c00682c50985035e4ff86b90416294a068c44f073e10f2064cc231a522222063c40d00c502f636786468173005c67040b384aa03fc4c640b1873e02360a6808c813f16e43ac86c8804f1d3c1238026812f1c840d889f6811b0b0c15a408993e624bc25140839a5227e43f288e88103237427a406d840a122a031c9f906de12ea027c4db0a0d01364fc823704ca0a42025c9f5181a1a5410a40378d6a2992018c9f906de1aea015c9f7028206c40d1401b95f2027a00bc9fd13e6006c0ea80170196012c4a3863d012e00ac3b6809b03ae15ac3aa8d2b177a27ec64984d5019200c400087930d4219640cc40178096005c4a3863d00561db400d81d5006e27dc3f38603173218ec1408a2b14da0514026859f052e114445c896113f618542918249168a1e4c4a2883a8057018c025801b009e32ac4ec8017128e18f404b809b03ae07540e7803703a615ac036825304862f5c060802b02f627ca015c02b023604641f5406d97f201b411b86a101c225444f9895b163608840b880b113f501b61298bd701820a94015828901d2270c4684063809e27dc0bd89f2809f006c04b809b03aa074c2b5804d13f608844f9404d80360a2a025cbbd003627ec4fa89fd013607540e980970ad608844f940498b2201b420e401b809227d400d89ff012e00dc1c0856b128e18f44fe809b01460294169878b04a61db41a8804b0c062e64343858f13e60d9c4fe8755125e020c330840113a219545de8363135227ea025c0370702006c4ff89fd05a6094c1a881d513ee11e421b845113e624bc025404993e601240268037070227f414080c6809301340e9801b13fe012404b81d703aa073c01b856b125e27f45de809b0502094c1b3835f13f6012c58e89a317861d542288877086e258420f89c30f8e0014248818b037a2f5c1218b1f025602f4040404b812e15ac4fe8bbd01360d9c4fd8bc30eaa012a026c01b13fe025c01b838103aa15ac4fb847913fa026c169843708a2094c1a889f30eaa24bc5de836313f6012e43b82008093104467a4031931e096403384d513ea18943b684bf0a72032426886130aaa1f2420d401b8036104c1eb825913e5009e3a787571415006e00d80d1004e1a844fe402b93ee0a942e5895a804f276400d823303ae07540e781d3011a012401883ab0096009c0188049011a006c1198243002e025c01b81d503a615ac4ad83d5128e0a7c5de89f70b9627ec12a8381000604f44f982a5083e00ac38884c9181208ac5e18a41049d012e0968d3280630124044808d13b2006c11981d703aa073c0e98bbd13f600c44a3808313e500c6013812d19b22af4214881b00620202024c98f177a27ea013c1c3171d006e00d8027085601245de89fa80932764418401b804e10ac4e180370702001c4fb8a2913fa018c01389f7145211b421589c303aa073c0e982f9009a006c011805713221afc099401b8046006c4fe80a1014a27dc04b8037070207540e781d313b233f42e58c310622094c05c83510522062c02481250096117a026c9d9004e270c215809719fa001c17c89fd014202944fb8a2908da005c01b838103aa073c0e9804d13ee0614129804e809b27ec129829106a2013c14d80f3083a30c45a6808d024a117c231804d075e))) (q (q (ReplayFast.packedGroup 6 0x103c51a843f019a344c3f282650d5a02ac622868d057a03a468d826b1782034c69585530aea2c5436b89b7136a23cc62d8d7b016d02be4a480350dba1bfc371866903d6079c72d81fb03ee0ccc5fd8b8d045e3594102804b04a232143cb8c45006e1ad453289f50d2a3034571806904461ab40df8d1d04d62f0447986290aa614e46898c0d15c601a468e86d71c0e32144fa8d6514d235bc6c48d9d01e6180c62d8501112a3664294853d120202bc6bd89b50bf903ce7038c0d0aea26dc4da8d2918b635ec2868245082e14a428c80f2815f2b8c2808e0711261fbc5ac80ae81a732144fa8695181a2b8c5bc8859040a012c5178c45057a09441568a651a3609ac5e0800b117a142c13286ad0c5207ec3b88a8103c2316c3ee8761162a21dc36b841f068226d46bd88f3016d02ae4fd80ab0f2d02de57188591c0e321462286ff0dc60af472d8bfb1a3614041358893178229a46c384171b3a14a43f7853d16b22404057ce130912369449d40ad804a04144e380ad0d4208dc3ec40ad938e0dbc13385c080a712040fc8403144d00be002826701360dbc2e089c703d21b72002c267002e138c1b08267002e0dbc00289c70b810016057855f033227ec1b380f707ce009408789f50eda022c133801712921894083802f128e0f8401c80b713b2014c57f8033000a053c0cf85cb00de1ffc13c81cb015a210a057c55f033227ec1b380f707ce009408789f50eda022c13380171292251c1f0803907c602dc4ec805315fe100c019814f033e01bc1ab835f043e01945e9840f0ffe033c5c48453030d02b6023819a804b0e5c1cc86a1015a01940cc89fb15ee04cc0bf89f5004a251c1b38117033227ec1cb83990d4202b40328af7104a04cc0bf826701160e541c68949005e27d44a380250eda18942a980af028200140dc83470b961d840e5819b008e210c62e835704ea0b045c4846d08a6061c24880d30cda1ef44db8574822f02dc1b080f78abe2f0a057cb4113f500961cb80ad00ca2bdc133819913f60e643508825026605fc4fa894706ce022c4a4836f03c607ec08b80af023a06644fd839707321a84056806515ee2094099817f03c627d436e826706de022c4a48367128e07ec52583e7005e07bc0fc8117015e001407b812f03fa009413a83d7058107f62e589f510860a0c0238ad30b8611b422980e90c0626246778186822f27d431484be815f27d436e80af0ec2251c4fd811713ea18a42a94117883e17345e18c5d1086011c2cb81170f95078e1cb83990d4202b40328af70cd105fe0fa80670cd104ce1cb83990d42099c27140f7876e0ed43cb80f6815b099c1cb83990d42138c0a08267072e0e64350836f0b82078c0fb8b8d026607d4606829304a227d434a80ad16f22b8c42c8a2f055a002c45e81fb06ce01bc045819913f6099c1cb83990d4225241ca8e5b071a381c6b283e7138e13046d286ed128e00bc2bb84d318ba0f3c4e58d1310861f9430b80470b862a343018c5b18c61bfc14b82650d5a07f403789fb132a1e5c0bf836518d61b720fecc45143a331468d826b178223cc0fe81cb17f632142808a69194e2e2c6ce8d9916fa2d4c29e8b591202384c244898f19461b520fec9f5128e0e344fd86dd0abe18945e1853913b2067c57f41e3815a099c1b7839707321a842e0836700de1a84656857718ba099c16a89c709821c340ec81e5108627d43b68625008e251c0b4819a833f0d944af834f070a20fa0ccc2bf06de2e6a087c267080e342a05bc9f50eda189429c409d83f61db40ec408b93fe11e4639402f820e00ba02ac7b3152901164ff8147033100fe0f08a330cd100b616a82d1059a053c0168af9059500b64f9804505a60afc4fd81fd059a053c4ff89d9106227dc168837f04a600b416982bf13f607f44ff89d9106226cc4fb8a3f01c20c344ad81ad17dd00b6260809d016e00fc62e802d0b7a157c0f18850808b0b4c15f89fb03fa0b340a789ff13b220c44d989f705a201141bf8253011626cc0cf830d05220a640878055111e34ba0cfc801033e043c14a408b816e022c51f895b061a06b45f742cf93b220c2166c2d505a22be415f89fb05a627fc16b888713b2147a10ac21515962fb452180f0859702840fe81d8858b119c2398ad2832f107c4b081968587317c09a8a1c857b323460382570dfe0aa215dcb8d15c6216215ccbfb046903b64fc823301d9040e4fc825302050ade4c7807f162d0ad64fd89a310750ace022867e8563207453b40d188ee051c06842ab81e22872036c38300d90aa662c8a1c853f28245e986f4852f27dc62d86ff18c633720f6c1ed15962fb45218c0a852704cc60b8bed00962ff46054037917600da147cd4d18210a2e6a68c2a8503353442342239606088a135cb031a6d099657d822284c72bec69b425798f61e6a005cbb70015025604a8c5084a302546294249812a002a123cad510d108d656a886c84432b546274215985e219a102cc2f113907b60f68866809301244fd41d78022335c4ff41d584aa26320e9c257077901a624c8068827b04f44fe40f5829a03d20e7c9f700f6150a071c0e313f9050e0a186a4838709441dd41bd85a634b20d8c9b50efd066660d89fe831b0f9c358418b88f22a8a0c2c38f0a1105de3668bcc824b04944ff40bd903602f20b9c9d705d905c64088c7e806f) (ReplayFast.packedGroup 6 0xe8e35c871314b501964668141047a1a8403241f38eba07ca00fc9fb0a4e12e465b85648033006400f432593fa094c1ab832481c727f405180e2874332b4331439796f22e3415e430b93fa08f4350830a84ff09fc41d429d93e61d741cb41cf8bd624bc0ab8ac481bf136c06f41b389a215e20d4c24113ee05040e78b31035206cc3fe829c85631a3c34982b083e71a4426981f280cb1cc424180e703ea019400d43978c6a2d9a10dc1ff043501464ff820b00a10e2e297838a846b2de45c68ae3046905a65718168808327f4050804107210e4e4fe80a10d8101b6201806c867b27fc4da898f10261b4a0f5c1eb0679037e2db82a701bd0e464fe836f190d0e3e3ae85eb0aa10e360478c4a871714842da8a02865327ec27a83288713062c3f1438583fe33d2196c9f70d7226dc19689ce82bf12440af4383814a1a9a194c32910790d762b0855f14350cd61988b6e85bf1eac46842ab93ee1b2c4ee4289953a295a133cbfb188a0aac11a813b1719008600c802082ef17840bb40c584ce0312010c9f70042262451d8288834f0b7c1708af9059505a65bc8b8d057104de2268335026d0196032807902d2069a1adc6a100350d562af875510ed0d3e10f839712410d1e4fb81f5028226ca0a4c1f50621033e067814908ad05de317817685c731144fb8c5b0dfe0b8a19ecbd308d62dd2171c2e318bd0c5e5fd8b7915c608cc4f98c07198a321411a817b18b509a60f3831680c727e4206804304d2018a0d6c483028207d407381ad151d0c7e1ac894a857b31145fd8215189a27cc11984ff0579047e3018771023d0c2e4fc836f0b821304021830a806311e401840f7863e03da19bcc0f037d0af660387f5188a0af4603872503910cd62168b0f05b20b843508d26833719140cd402d93fa00b459541af835e2dd2199c51f13f902ce1ca80b2865f204c1f7404f8b6e1a440274249812a0922195c625020219a2193c5310cad0c961b585be864706fc57640c5820a041c0624321871a03ac082826706de271c2e081c30d410c162a98305196d0c7e1b78cae863704d4047431783d62b4a181c4970e150aae60682ab13e9023e5bc8b8d0605012e5bc8bfb01e1007e4fb81f70282007c010808f147a012a161c6a701461bca15dcb790575025e6228a5916220b0c04b82f516290c56658841e855727cc5fd8695055507560ea8d6e862708f4207421b86e2086a188c107014a19a20a1c10502850c364768e22860f1814558430583f632b2097c2bf025d0c0e5718500856737f415942f9925e18a449142f79a261402179c77b053d0bc64fe825d0de100be102802e85df28d400d40fb86ea03ea0c8cb430f260642004c9b100110b5e2788e2f05ad0bb62f5892f032d0ba671787f0836b06d40d942e79c4e1ee2171cae305710b761fa8d0a83db2fec0f642d7848e389c26f87f1046d0b3e12684de852f37ec14b42cd9b321fba15bcb5912050ace5ac8e14853f2cbc4814297965e385214acd891b3d0a4e6c388f4851f361c6cf4249849222f2145c8bb117909e672d891484c7396c44d424d9cb62b82123ce5d122908de72e8ae083372a840cd4087810e27fa10dc3fb043503ae1c680ea818303044fc406d890201b2119c221048d050e1c9814284430854110422f8d5a23ca10cc2191669089600b8d38843711f4411421183f60e2202cc059043508364d18c6112c225fa0d9c1b30a81072635486af039107f64fe835f06a102664fc809913fe067c4fe41e9928e141204cc9f913fa026415f836f04a60d641a8409993b227e44fd89fd01320dbc00b834c818308cc060409985a60b5c04c41e385a60b5c55241d59a3a29a204bcc71012e31ba0e5cd13004907265ed8134818f031c4fc4087810e057a064c0c91add067e12980170d4d066650281988337190c28b41998e4e107a0c3ca830515009668d802482ff28bc64641678422083432d4133859e27fa012c26b004904be12e83590f21047600b8c84822f27ec126852481e70adc41840d393ee316c37f83d0819b1bfc60340b78eea35ec6c140af9a36098a056c047056502ae1ca81d480e734743f9405383f61dac0ec405192ba27fa025c9f700e630c201fc7e513f100be10a804b17f900961478d291a61002e53b8688800b27f44f980ad015e001400581410155002e0a0802f07ce0094056819913f6099c1f080330016089410f85b50a46110411583e3000a014c045836f016e0d9c6578351014e1a8416b80cd019e150420e878319d201443b0875d007e0a7c0e4838b08a222043fd40b793f608ac5e180a71292263c12740af83d6116424a40ab83de079c0f0400b805e0f9c01280ad033227ec13383e10066043c4fa83e30072251c0458b79000a014c057802f07ce0094056819913f6099c1f080330456043c4fa86290072251c04580051aca0dbc05080a5014e2e340058367110622141a88d1305ae0b4426087e5146a02ac4ca875d0ff621dc05b876715021ddc3ee841f06ba0ee443c8a191806282a05bc53907720cf446a80e90d1902ae06689f50c521a34074816701a6154c2ba87730d0d002e1f38025021e00bc5bc8205009609444fa8695181a02845718b8d10b228bc156800b117a00146428a650a16028c05380a5015a06644fd826707c200cc3148039128e022c6b280ab004a08dc16887d88157)) (q (ReplayFast.packedGroup 6 0xdbc01588191752206c26580110c160d9c0d9857715de2f3c2a580e4805700044f989f513f201e401540e194b22c4418d8892805727dc0fa802b09920382015c75d13f6149c2bb83a509a200aa08bc9ff132a1d7458e897b0b061eb4015855d19f503960a0888d0b3500ae4ff820b13ee05044ca802b179e270c41b407993fa0b4c4f989fb13f2094c1b780110c160d9c0d98078805717ac4d1875d0a4e2f3c373838f00560684074807d0b2a1f5420d407993f6268c4fb847902b227f416989f3000227d40fa852701ca1f8c03f83a5179e28e41c7839d0736068403c835a81cb27cc3ae89fb0a4e15dc26985eb134600044fa89f708f205644fe82d3163a25ec2c18cff0f5a2c1c398811700fe06040724117822e2f3c0c0862082db0acc15b809081fb027c4a78e0681b337cc1dd407586ce06ca01ac5eb01110026264887e800327ec00489ff13e619c44fc800110322ea457789fd0f960dbc1298cdf036500064a389f30c5200d416d800913fe27ec1d1832d13f2000426480e0800327ec00489f30eba00d42f289ff065a251c31482db03ea03644ca805b163a11140c189f90ce2149c2bb8bff0f2e3174268841b05fe27f43ed8853031a094c14182a50a8219c43ae89fb0a4e15dc268841b13fa094c0008c5d132a20f41b7833900ea05b42b083a701fa0b54177416d8eba27ec293857d046216ec2dc8329199103864fe825309c6004405182d115f207d405286a1146a03840f0816d12b503664ff89950a4e156c36287d3106e15440a08ade806b27e44f9800901b213244fe8253006a2ea41b78350806b00244f989f901b208344fe8253059e158401a42cf93f60f8c4ff89950eba0b3c26888510b6a0bb2167c9fb13fe265433880d90c52016c4428883125e17ac56d80890d1e19d2106c00913f627fc4ca89f30ab61b141f184a705d903664ff86710eba18a44fd89950a4e15dc26984d115de016c1b28bff107a062c20f87cb10ea21f417f87db10a60ac450580d91325062e1b28c8a82c30a7c14b809184f20efc167405b93fe274c4d784fa801327ec00489f713e6016c1c38629128e268c690892f16860bfc0f9820d0f962f0c416838a80b727dc1c389fb13fa0b4c02d807f012201fc4fe87710a6a05341c44091874e0bf420d83090bbe05343f1405b93fa016c16989f70ee2180c4fd8527074e02440dd832d03162ec42c389f9169213240084091812227f4169838713f60f8c20f82fd083625b44fc80010f3e1e3c13080110d4e177c1b380a517fe05843f143a793fa15841a6836f13f10bf60d984c9002227e217dc5b716b9062e0a6818b0925016e4fb877112d6016c0a78b3e802300444fe42eb93f6268c52282fa85b71f7454084be846f0f8c58e89a3125e17ac4bd8cff0f8e1eb42988bc3010a156446e86571106221439483f0813f37cc3bd8236801327f44f9800905a6027c2b0834d06de27e204fc2d308f227ec04f8b1900fe08c4264801113f108c64fd89950eba18a44a38527169206cc5fb83650b7616e43d685e50bf212e4498892b0dfa193c46b82fd05d62f3c263409f87c61d744a38b1d134634844bd8cff04c21eb43ef835106de27e2008c25311610026004856113fa27e412986a6801327ec4fe89f30eba0f8c008823113e627ec4fe89f904a6265403f80090eba18a429382d30d4e0dbc1a883671776007c04f885f10c62862118c2310ac227f4169834d06de27e2118c9fb05b627cc3ae83e313fa00463148159002211dc4a382d3156e022c0728231074e2c7422882610d42135467f83490f5a1f7a16dc9fb132a27f416989f30eba0f8c4fc824104a60dbc16d86a706a202941b1894f19fe113453c43eb8776388a1d0c1fb07410c364f98bc3192e0f4a17dc9f30c5227ec3ae85eb07d62c2417180890a6216d40428885110615bc17d86930ab20fc432b42a393f20fdc151829a85d3298452482e9061a07321f8c89114150fae4f9892f0c522f621f1c75d10ed0ede5248e23076d0f8634d84a087bf27cc49783d287732d5427883b887bb11dc66a86f101c62dea1dbc90505d20eda1dcca49077e388c0e641998eba17ac0cc43b787720edc27943d5877a0ba41db84df07721dec71143d393e629dc68a841e87a31eb45ae841e83d707ac4fd41cd876e0ee426f415f829a10fc46680f90c1e057c0f084cb08361d8426881cc879f273425743cb9c460f12179cc590469091e1298bc306de091a16bc1b703720dbc18a824789920d4211bc90105ad07e63c389fa83d71e5443d87fa833325ec0cc40939b060a545be84f105e6091c26f823711da0efa034c0690126347425a414b948e07ac4fb4137826e10e206fc4d301bd01c616a814b00e103ee20581f901f5098e714826285d338a417443c59c521ee21e1ce2704c50efe71382e8877b37f470743bb9bf624f2135cd1d04d50ee67178808848f38bc12342799c5e09e21dbce2f112d0a4e5d3829285030a0414943b58d5a0a4a1d7cba711e50ab614088f28443088415643ad950635c2183c30713fd0cce4ec8332818b03144fe432f865e27fa18fc31f13f9067e0cf89fc801322440044087810e14b4008835a82bf0004560815f0d4108ce5fd8232874b27ec4d186a2862b0c544fd423184621f5a171c9f313f624bc4d1801e856b1e4c15a411996f20b8a024c1190091) (ReplayFast.packedGroup 6 0x381c4a4802b023a317a012cd1316f208140008c45012a0374124861713ee1bfc62d8b8d03da27bc66e826513f600846d289fd1aca32146038bfb004a02bc11a8c5f00e6056407e804b0eea2dbc5be853d00ca22545aa802e80cb00044fb86ff18b631145fd823518be2bb2025cd65000227dc37f8b79040a311404a80dd18b62e340f689ef19ba321460380250492185c13280af13f600645fd823518be01cc07e815913e607d40a08d7b1366360c1478b7d0a7a00bc5aa8a611b1e364452c8ca91126220443d81c90006023c607862907bd00be00c89f70122022c0328e06804300840cf89f8804327dc000814713fa2de41028c45012a03741248d130c2e35944fd80190dfe316c64281f514ca2fec132821513de301c0128079181e012c0108775045e00bc4fd898f00fe008400c89f713fa27cc0fa89f904a606d40728b1d06ce328c0018a85018100be043815918be034c0b4813f034e02840ef834d06f60db405a81ae804301e46078d651a262de41028001188a025406e8c8514ca27dc37f8c5b003227f45fd821513de301c01282490c2e09944f981f5028e36944fd877b1af626cc23c8bcb076a00845c6811902b2360c147802f0a7a27e412981b50d4e03946f98b1d0ac20d9c14f8b1517862d540e4838d0191021e4fe89f7028e36945b78b7d0a7a27dc0fa847905a6021a064c2b3077e0f540e68e071c4604dc06c407993f601e2043c23b013e021c7034079803227dc4fe89f3128e0be40a382d308f227b46908261125e07d44fc81b50d4e03942b083671786080400180c11509006600c807913ea251c4ff825913e5025e6948d7b1a2627dc37f8c5b180e250404b40798032067c4fc40419aca27ec5bc8b8d15c6128200cc9f5128e006469089f2805f35ec66980e10ed100664fc8bbd008227fc00089f70dfe2de41028c45012a037462d802f13de33746428c0713ea27cc34a89fd181a012c069826b13f21f946898073030e00646d2862904c209242858223028227ec6b2877501fa204c4c780c916de29145be88fb00f207dc1a580a106ce32b42b186630c46107a03ccbfb0eea00044fc87e5181a27dc37f8c5b0ef631145bc8b8d011e2b8c44a8d2916aa12840b6404193ee27e413081b500f1006600089f713f209844fa89f300f206d46bd87e50dfe2de41028c45012a037462d802f13de33746428c070d2a27f4606804b01a609ac124850b04462ef46b28bc1052627ec1b78da50c52050468980730192360c1478b7d11f6070c0fb834b014201ec1ab835f195a198c311877916aa022c70380fb0032055402081a883872fec00089f513e636946bd89f90fca27dc37f8b79040a311404a80dd18b600bc4f78cdd190a301c34a8c0d0096034c13582490a16088c5de8d6517820a4c68980730192360c1478b7d11f6098403c81b50ef62e340478ae31126298415b827909be09341df82b30a2234a20dac9fd0706070a03cc9f9177a01e46f9800113ee1bfc5bc8205188a025406e8c5b005e27bc66e8c85180e27d44f98695181a012c069826b1b4a0924285822313f21f944fd8d650eea2f041d784eb1a2606d44fc89fd04c2077405086a683bb27dc4f98c8513ea1a540008c45181a012c06980790dfe316c5bc802f13de301c68980731aca03246d289f90fca081404a80dd19ba09ac5e089fb0eea2dbc5be877b1be609242858223075e13ac14f8bfb171a023c571889516aa0a5c1df8d29039a12841f541b580e603245b78b7d01222d5444a8aec80f327cc606804b190a27e45de89fb1aca07745fd8df3000227d44f98da51af627e43f289f70dfe2de41028c45012a037462d802f13de33746428c070d2a27f4606804b01a609ac124850b04462ef46b28bc1052613ac4fd894705f209843bd854f0d4e039423c82d3171a028c052836713822b8c03484d50326360c1478b7d00f20a7c4ba81b483bb00046f989f51b4a35ec4fc87e513ee1bfc5bc8205188a025406e8c5b005e27bc66e8c070d2a034c13582490a16088c5e0829309d635ec6d28d1300e603246c1828f16fa024404bcd7b012d070e16189fc836b35ec6b2800113f21f944fb86ff188a316c5bc802f13de301c694896f0326360c4fd8c0d13ea1dec6898aed1126298414b83bf05d207347038e2315760eec0fc83e0812f2d545308097189106ce26683cc83470ad44fd40c393f6218406140e593fa0b4c00840999be608bc0724001800202620ccc4f116aa0662000c001177a27e20d0c5b709ae2c2a06dc9f70a82036c0da81a283230d640c840e589d603920cccdf30ef60eda0c8c25316d906363a589f48317251c17c41818b6a0c9a0b0c9fd04be2e120acc073019105461cd82d9038503f61568be7050103965108b7d013d01d64d1875d032233fc2ad83e2800327f44fd800113e627e4129836f00ea27fc16986a70022182c05180a506ce06cc06581d316b6054203ac3870eba27ec2938995074603945f2881917522bbc3e58075002103964fe836f04a627ec169807f0022182c1b3818a81970e1c58e89a30b061f2c0ee83e3033102466f9877b02c1022e58089050ef6024203cc159011603f4065402b8ef609ac5e083b514422df429e890104f213cc12683bf16022d546c181931a2601ca000c00113ea27dc0fa89fd13f6149c4f9875d00f227fc4ca89f904a6)))) (q (q (ReplayFast.packedGroup 6 0x381c04c8d8f1b2221ec4f9806593ea251c5e186290a71017e169836f08ea2aec18e81f903d601f41e8403d93b203ca015c17f019a00f200dc02b13fe2f2c00d403d8552095a015c01b13f200b400d89f313f227f41b98019138a06f436780648037006c0154027990a02ba00dc03d00f2000400c89f90036381c4fe808d0fca2de41028c45012a2e3457181ed0d6a009c6428a65049212cc0418d2913fe263c40987751b4a2ef4060806306de359452284fd00be027c0478071035a344c11780c918b2297c6f9819309d62dbc0b48b7d18be2ca4048408d93e601e400c89f913fe02f46a0806480f301e400d8e07011a05340eb89f8811b27f400d8e07011a27e45de89f30036381c01e80b5003202f44c78813148a031a046c9fb058e0d640718161129e0232063c9f9081a27f4497824106de0b4c5f080e50d4e018c063829b0c16239413880a3129e011c5438c9103f6057a05ac019017a263c409817713fa27d44a382f90c521dc416d8977145a1c2c2ab89dd08360f74650403d96f208140008c45012a2e340f686b5003227cc05a89ff02f632145328249096635ec00d8e0713fa36944fc87e5177a0dbc4fd8d65017a34a40418065007a018c02f8d13169e1fd403881ad185a31645e089ef1442301c5be8a5f0a7a064c6c18b55012203264668312816b02d400d8e0713f2103423a89fd05a60dbc68840b58036381c23a89f3003227d44fc86290ee2090450a89fd008e0b4c1b786830531021e4ff89b7149e1edc40c804f0c0901ce6bd8b5514c229645888893026a0c8a00dc01b005727e45de89fa803702d4015807313fe204c000898f148a35944f989f90fca00646d289fd004e03d45bc8205188a02545c68ae303da1ad46428a65049212cc0418d29017a1dd429d836f00ca0304689812309fa30b45e083af011e297c0c98b6f16fa14f40458b55112a091462f808705a20b541878bef088203242b0801b17f60bca064cc8515c62e3400c800116f22fec0df8c0f0c521dc417d83de810f00044fe80c1190a048c4fc836f15c62e345bc860b00220d9c5fd8087066d02d65de89f8815f34a40008ae3171a2de415e8d1314bd027e5bc82050002311404a8b8d03da1ad45328bc11a2630b2047cc85057901ce0398079833e27e2039c9fd029a00ac04f808f13f201cc2b086a680e72de41028001188a02545c68ae303da1ad46428a65057a27cc4fd8d2919a227e43f282490966088c01587751aca072c1d78019017a01cc4b18975148a25dc4e98bfb1b4a26fc3bd836f01ca01941b380c100622f0c0918df31a2601e42758a5f181e24040c981bf16de2bb45be88950771027e01f844f06b20b1c0e3831906a100fe4fd80af1aca36945bc82050002311404a8b8d15c607b435a8c8514ca092425982bd044637cc3ba803f1a5233440e583af09d6027c5be8b6f0326344c52f40af829a1f8c50b831907360e7456b408f977a27e2043c92f003218a43b8830c80e727cc0158073177a27e2039c00116f22e345718c85057a2fec00c89bf13f635943ba898f102629145bc82050002311404a8b8d15c607b435a8c8514ca34a466889f90fca0924259822303960ebc0c58c0f13ea36940608031024637cc68981bf09d605641228072804f27fc00c853b0ed6157c0b9812519b22764365833b1042207c4c3819b004e297203cc9fd05a60dbc30580190a761dc430882fb025a0cec0da8189083d012e00c8603128e0dbc16989bf03ae182c632804a80e72dbc44a8b7d033100ae0158bbd13f100ae01589ff1af62de41028001188a02545c68ae303da1ad400c877b049227ec6b28133017a32144fe8da514ca12cc4fc87e506de27cc694808300ca00f45a78d13185a2f045108b7d0a7a240413c84df049a0efc5808b551b06064c15e8a5e80cb00640bb89b713ea251c69086290c061dc42a285c30e1628b4023841b05320c042a08cbb00c1013e4fa89470605012e00c89470c061dc44388288805700ac5de89f8805f0534169869702a21f8c1378471073a0ec41d986a119c21cc41ab826916ea0fe421082c1021a0424334402b96f208140008c45012a2e340f686b513f21a9c08e8a65049212cc4fd802f13e6020c69489fd125e36946b287e5029a029405184f700562f046898c2c807b0dbc00c8d8f1b22296458a8ca91102150402f8bef030600f4121858b05c900be5bc82050002311404a8b8d15c607b435a801913f601fc4c78a89190a299412484b3136e35944fc87e51af61dec4fe8da506de0b4c1a8860b06ce27cc4978bc31a52020c01780311be6239458a8b4f09d6240415e81cb14422df427883bf039a388c5248b551b06064c6898a5e806327f4169836f06a20d5c2e080a3014a07f40a681d317c2197c5ad80f9019e11c42328cbd01d20fb41b48ad307f2340c160824302162c4c469402f93f60f3c00c8177131e27d44a382f90c52180c3b889d30e1614e40c68b2510e621e430c402b9af6239458a8098803300645de89f8804b134c027402193f2094c4fb814700610066010801913fa27e4129802c804300044fd802113fe263c6d289fd16f20814622809501ba092468986171aca00644fb86ff18b62e3457181ed13de33741328025067a27646bd89f90fca094c1b782b9198a27cc49781f5051a05044d986bb172e096c3e187811952) (q (ReplayFast.packedGroup 6 0x321453289f313ea1a546068a6f039627e43f28c5b13ee1c1c37f80711b060a3c093850b010633441498da516fa14f4013877b0c52251c16d808b0c5224bc4fd84af13fe263c2f585270416014414e803503e6065c02d8bcf0d1e1a4c40e81a28117311417b889314c201546898040810f27cc4fa802713f6021c4ff8175131e1354005807993ea1dc430189ff02ea27ec4c783cf0c52251c4e98539031a1c2c29182b100f2181457787931075002e4fc89fd06de27d43b88603004e27fc05e89b713e6000412a84fb03c62064577860b048e27c40ab82090015021e6bd8d291aca2b8c5c68b79040a07b41288bfb0442321453289f313ea1a546068a6f0396049c285808313f21f9466882931be6316c4fb86ff0e0e01c46c1828f0a0627ec3bd802713fe00046d28b7d010e245c0458157131e19c400c8583039e2f3c3e4408b988a0bdc4498a6100aa344c02040879af634a46b28ae3171a2de410281ed04a22fec1108c8514ca27cc4fa8695181a29bc0e589f90fca316c4fb86ff0e0e01c46c1828f1b4a2df4093850b010633441498df30a0627ec013877b010e27fc4c7858300a20a745e74087988a0bdc4498a6100aa344c0204055856e00044fe89f9004e0acc1e1805509be381c126832105ce37cc1f5407993fe2bbc5294073804e000400289f7177a04cc4fd40719a260562037c14902a601961a7800080c70d7443b405f8382076202ac905007f0ef413184df049a0f143bd8e22807700ec2a34033800224bc1eb8033192608ac1278200807727e401d8ce4806f27d45e88a2c805f134c01740278002009c11289f8804f27f41698001004e03fc4fc840701ca34e41c2835706be028c052878b021e00ac13b827b029a32f402a86b6806327f4169814d0d2e10ec65e843308e211241b4402b800209741f282dc804f27d44fe82d3000227cc4fc8bbd01ca34e44fd83670ac2028c052878b004e27f400089f91a7215840728367177a2f2c4f989fb00fe263c5e189f5128e18a416d814d005627d431489471786000423c86e309aa33fc53b80650006047c43b818d03f61d8407481e1178a0f6c081402b93ee180c3b889b70a8a017c44c4027961a27dc301877119d610ec4e1801b93ea251c1a08064803317ac497862903e62cd2000c00113fa094c4fc400180022ef44fc4001800227e4016802b13fe27ec4f983cf13ea251c17c89d300610006000802b003227ec099801b13e62b8c5c68c8513fe263c17a8d25088a31145bc806316fe204c5228bfb004e317c0df8235181e31643758085023e107a013c02b13f6000400c8133007e34a46428d6513f21f9404f8775004e064c5b78b79040a311404a8b8d03da00dc041822f1b4a2df429e8aed112a2d5404580911c0e2334206830a80c700ac00c89fb026632145bc82050002311404a8b8d03da1ad4532803713fe006c01f80831a5227e43f28d651b4a27f417a8d7b06de344c6168bc1076a2fec18b8a5f0326360c14a8b7d0a7a018c607854500de044c08a829080c700ac000801913f604cc01f89f913fa2b8c5c68c851aca36945bc80730116024470388cd047a018c350839080df27e44fe836f005627fc00c8133003627cc6d284450a8a012c681866901be028c052877916aa022c04880c91c0d012e2a28121023500fe4fd802b13fe006405e8087139a274c4f98031803227d43b88603128e27ec05e898f136e34840bb8629175e082420d8aef031a0bfc18087fb00c22384158402f8b6e1602015c02b177a27e2015cbcb0056067c4fc402b93fa05344fc802f007e00ac4fc89fb003200bc4df80311be61dd44fe80e506ce000400d89f305a60dbc3058bc3125e1f946948b7915c62e340f68205188a0254642803711d235946d28d250ef602f44c7881315362914689809f018e047c1178e07181e0e5c2758a5f1202064c5b78b7d09e20efc0e68e2314922d5444a8aed17f606fa01fc1d71c0e00fa017c9fd13f2000400d802b0fca34a45bc8ae3171a07b41028c45012a321401b88e90d6a29940a68d651b4a34946bd804b005e075c6f98e0700de27f44fc8001029a012c0eb8e0705a627ec015802f1af603941b3801b13e60dbc3058bc30fca34a45bc8ae3171a07b41028c45012a321401b88e90d6a29946b28da5088a006415e81cb0132363c6c8877910f6047a037cc0f072e072c1da84eb0126064c4b78bfb037d012e6bd89fb13fa27e407283670002006c01589f305a60dbc3058bc3125e1f946948b7915c62e340f68205188a0254642803711d21ad4532814d1aca369469280190ef626dc05e898f0062344c6f98a9b09aa30b42db887717822d243b083b500de13ac05f84290886012c4fe89f90d4e029405180e506ae0b4c1b781fd13e624bc206824105460a6c0e0827102be2b22025ce071202047c607839714be064c6c1829516fa13c4174889315da2fec0df402b803227d43b889fd029a27ec4fc801b088a0dbc16980e50c160d9c015804b192e263c4098ca2805727f44fc86a7014a028c072836705a60dbc3058d6513f634a45bc82050002311404a8b8d03da1ad46428a650036349460682bb0056072c00c89f50ee21f9401b88e9029a36946bd807113fa27e4072836705a60dbc305801913ea1dc44a389fb003611144db898f00fe151402f850500ca27ca038c1d709ee) (ReplayFast.packedGroup 6 0x1a8402c89f8807b00040a683a907561a8401e81da80b334e40004055829a02ea01bcbcb13ee27d43b889f9000a26fc022804113f600040a6826110260aac0ed80a50ac2028c64b878b121210f416b8036809705340008c1906ba1d844f9887719fd01160008105020e16244fc8969008a000469c89f8808b000408281070b120014051878b008a270c4da843a808b000408286a113f2158402089fb000a098402a807d008a27cc07f89f5020209842db8c970cc6037c32b87770ece1d7c1c0888b0cea01641fe804a80b303fc4fa8a9704860f6c3c44045808a039202ac005008227ec00089f301fe27d44fc81d1020a1a842b08101029a098402a833f008a000c64b84db0d22037c3b8891107b6044414d822d1861015607289f8809708e414d4045800227cc2b084c9178603fc4fa814d020a041c2c480a30f1630fc0808045000227cc2b084c9067e03fc4fa81050d42180c3b8804b008e2bac00d404b81fe27d43018baf13e501164fb89f3008a06ec49783d2808b107c01d818509a901065de89f8806f000401b81bb12360f4a01bc961000a107c01d87a508ee01844fb400f820a003c0098d04805f27f404d836112b1009e0db81b906290066000839504dd00264fc8045004e05340008005003200241ae8c28803327cc0228027000201040028019006e00240598236803327cc3ae8045004e01040a6800104aa00144fd844f0bd627f401b82f11522038c01782c7014a0e045c3818100310116000804113ea03fc01380b3000a27cc022856105e21b644fd89f7025601d2022c00113ea009c02080ff016627cc49785eb0eba053465e8255008a149c4d188a704561e544fe8b1d053a01d406587ad08820d8c4fb8ce912e60a140fa8a5107d20b1406d4045977a27ea020cbbd008227ca021c0050abe0712020c9fb0002019c004403b8a2a001201bc9fd000204ec0044027977a009c00440358fca061a00fc9fd13f2026c538401793ea18a44a382da80172dbc05b82948013007c4fd8005001227d40958947001627ca004c01f002e27e44ff800113fa097400485610d4d00264fb80170002011400b89ff13f227ec00289f5001208dc4f9401f977a27e2004c00913f9005e4fd89fd13ea001400089b5132a204c00b89f7000a27ec4098287000227d44fc803505d5005e1978837005a246436f86e50dc21b0c04280170f96030c42089f2802f1b8437286df000a27ec40989950a4e000412e89f5010a08641f389f3028a12e400f8571002d00d64fe80c50bad00ce4fb800101ce0f0402c402f800227cc11483e713fa064449785b2805b0014000890707dd0026000800513e61d744fa86290012028412a83770f620b8a013c00113f2101c12a800513f627fc4098995136a03fc4fe8b71106e0a1c4fb814f03ea286c05280a317e2045c4f9401793f600140178ce90aae09fa005c5eb134627d4497862903e60b6c0cb400593f20014005800106fe09541c9400593f2002c0008255005a27ec01389ff000a263c4fa8603136e005c4fc800b06fe000412a89fd027a25a41908033014213141b389c713e62f244a38c1311ae170c45288a11146059c1278a568067002c00089f904aa009c4ff89fd098a20da002c9f70002005c00289f8802f005c01389ff13fa27ec4fc800b06fe000412a813d12d202842628367138e06f40a789f31826009c4ff89f50c0627ec4fc800b06fe000412a80370a8a18a44a38033015a0a4200bc00b13ee01ec4fe89fb004e27fc4c789f906fe000412a813d12d202840fb84c506ae271c03681410cd220cc59886d303ce2e7c5c489c301da00ea005c9f9177a002c4fc8073001627e44f9800113f6009c4ff801706aa09544fe80f7125e2a6a005c00b177a27e2005c9fb0016010c01389ff13f6263c4f984d5000227e400589fd0182048c2038255172e37cc6bd8d291aca2b8c5c68b79040a07b41288bfb04423214532803501ae0af40e581270a16020c3f28cd105263694275877b0096303c0df896f0326360c1478b7d00c636946bd8d291aca2b8c5c68b79040a07b41288bfb04423214532802713e627ec01a80d7057a072c4fc87e513fe263c26a800b13fa0304091804b181e06fc4b781931b060a3c5be8001080e09545cb8c991be6049c285808319a20a4c2758c450ef6016c62c82f71126298402a8d130081018e4e58b5500aa24ec5768892808700041f380ff13f2101c12a89fd06de342c03283990d42138c1c88b77008609d433c405b800205043da8062809700044fc836f01fe27cc12a802713fe1dc402585450cd2340c61b856101be011c5558cfe806b00044fc800b13f609544fb803513fa0146000881501fe01ba01ac9fd13ee05041a3800113f2101c12a8b9713e6009c4ff80c1083a1ed41ae892f088221dc54d400b93e627d44fc802713f600d44ff81750002021c4c789fd0642002c4ff89b713ea07a403c400b804e27fc4db89f5001605ac41a40359aca35ec5c689f317f632144fd8c5b13ee27d434a8b79181a2b8c3838aed112634a410281ed04a208845328a6f039627e43f280711b060a3c0a081270a16020c66882930ef6009c4ff8da516fa14f4530805512760f3c3148947006a363c6c882db13a621ec4408b150d3a14e40d58211031900d66bd8d291aca2b8c5c68b79040a07b41288bfb0442))) (q (q (ReplayFast.packedGroup 6 0x8e19e8004803b000c4fe401b93f21f946948d1313ee1bfc6038a5f03263114069809715da1dd46674013912a2eca007c013005e003c4ff800313f9003e009800f13b227f457389f50d2a27ca009c9fd003a27cc4b2801b0d2a27d400089f9000a004c5de802193f6263c522401d93e61a544fa8441026a27f4060401b93fe000c4fe400f801e27d434a89f2801f27e4007800113fa026c538400f93fa003c00988cf0009004e12e800313fe2ea46108c1f027204fc692801d102627ec1ac845b063e01241b8845506d1003e692801d001e00144fe800307de1f0422889fb06b20afc024400f802627f4001800e802727dc4a689fc801f063c0928ae6801b1f1415389f88007000c12989f880070b4c1578002800f24bc4724003801a27d44f986290002001c4fd80b117960004002800d13ea001c4fd89f9032a003c00189f3029a11ec01d81bb125e0f4a001cbcb0002001c4fd801313e6002400689f9032a00140a6847b06b2113c16389f504ba000c2db804309b600941138c9718ae00a403e81fb13ee0b2418880d10f16006c4f889130ce60b7a00dc6630ec207840828af700d6087410b80770046015a00ac9f313ea0cac00a40138ac20bc2007c1810ac20bc2003c9f30036028c2b08005000e003c03f898f001a27d40a680011796004c64b8877004207ec3bb87670ec21d7c11581e115ee087410f87fb01022a4a010c01b014a00040518561000a001c00689f913ea05345e58c9710ee07ec3b081e1020a0f62009c021000a003c4da800d13ea004c01881bb007500c600b841e80432f2c00689f9003627d42b0800f00fe263c002852310ca06040ca8bbb01c9006e4fc8d39000100564fa83a10aa5004e007892f17c22a6a007c001001e0e7c574400f801a27d44f986291796003c0ab892f000200144fc8013128e05c40a6825d0036001c052856101461e2c00a89f3178613240724015802a06742db80250aa6134c65b821303f61d842ff81e10836041428e8c570b121e841be401b800234e44fc401993e60c144fa4015829a278400689f5000a000401d841f138606c40d28b948027005c4f9400d93f2000400680a31a710036006800101fe053412e801305a600644fc89f300ce32f400a800113f2029469c40158f162e1c0158c3f0892110c00a85610036000412e81ff007a070200dc1e10ec2012c43b8b6b06c633fa00ac32500bd004e0068001029a09744fd82c7089e0d640e38b87014a0d4c18c8004801b003c002801b001a207c0b8878d13f608ac1ac823e801b000400689f703ea27e42038020801b006c0518435002a003400289b5000203fc0a6853b00a600c44fc801313e500c6302841b0c0218540948d188027006c05182e1029a000407f80530aba00c4103800101fe006c05185d10156157417080150026097400784cf006e263c4ab898119fd00de50889fa806300141bc834c8037000412e800f13f2101c01b8243003627cc511836f09c9006e00d803113f602f4007800502e2106c0bb89f2806f27e401b83810002101c07f814d04ba0b4c1c28d39033e07f40528cbd0f1600ac06a4037800227e420380ff015600c44fd807f000a263c5228bcb003602f400781710a7626d412e853310ba0b4c1b7860b006e060c67f89f2806f27e41b7853b0aae1eb45dc81a1041e2c2c20d81fb008e10fc188804d081d00c60028359058e0534000825d02c20d443c583191671006e00089f703ea27e42038020801f0b4c02089fb00020534002800f003600c41cf846f121230fc2188a3918c227cc409891b12222c7410d89f914a20dd424e89f703f628ac62084c9062900c6007801b0002001448d89110062003c00d816502c605740ad8045008227ec000814d000a09840e08405006e001c0528561014607845f8878b13e61d8461f887719fe0d8c1b88350806f003c00d815b02ba00040b181c1008a01044fd814d03b227cc03389f8806327d44fc8a5106ea100c4fb8b991886011c500400f93f200041f2804504c20fcc4ef800f07521a8469c800080370114000826100aa27e400d8031006e079c5ba8b9f19c500de0a681e503de2e7c67180588063006c01889f913ea0154022814d000a098401b800513ee26fc01889f513ba006c02a804500020534130839f06922e7c05489470c6d00de01b82ab0096076a01bc031003627e402a826108763384000804513f227d44a3800513ee26fc4ee814d013a2e7c01c86370151006e5e5803113f227d402a8045000a01044fd8001029a098400380a50ac2028c3c58909187e012c0f081fb192e016c264835f06ae04c44fb89bf0a76180c382801b008227ec0028813006e328c2268cda80372e5401c801b13e5016e00889f8807327d413083c7079200e448d8a1504e612aa02cca090f46213a025c1e716ea00f65cf84e680630154022814d000a098401e803100aa0114000814d04c20ea41d586a10096098400083a907561a8402a81e716ea2e7c55f404b83b607940f88b9f017227e2018c4330892012c00380308097053402581e716ea2e7c55f404b83ca07c45ef81c0807b0154022804113f6000400282611026263c02c839507520eac35089570ac6012c4fb803d03ce2dd45cf8abe80b301044fd8055008a00040a689f904c2348c0878cbd0f462e7c1b5835080ab000402a83a90756) (ReplayFast.packedGroup 5 0xc6b2800513f634a4004800d13ee1bfc0228023190a301c0148c5f03aa316c5fd8aed112a010c06e8cdd0396002c0098cd1188a0a2c285808313f21f943ba83af0a7a30340088017001e2b8c3bd8b791a261fac16682b7003a000c4f984d30b6e000400289f904aa1f045bf8b8316d200344fb814107ce03ac0a18101005a245c04487a9003205c437b80a70d421e845a3401d9be60a5c00e8da5079612841dd401b8fd6381c1668901160200fc6d284a0802f000c4f9800513f62da40108017083d0046001800513f634a40048043001a037402289f70dfe33740118c85180e3344622828b0a16020c4fc87e50eea35940e583af0052317c0ea800b0a7a2de40788b69001e316c571877b0002009c6d283671a26006c25082b70566007401f83cb1c0e0eec6f980eb138e0042014c00d18b62b8c004800116f2099a006c9f9177a000c4fe8029014e001429d802f0ee200044fc800d12d20bec301825d13f62da43e0802113e6091c53b8961083e179c5f1803707fe243c3148686806f000c002858d01dd00be4f989fd13ea27e41b7802e80632df45aa84f114920f2c00e402f800600044fe80ff13f224bc12e8029014a028c2038bf1014e0034002835117360d9c4fd87c116fe2f0c01c8919122e133c0244029800227e400689fd04ba0dbc2e0400d93e6000c4fe803d009a2ea4000804b13f20974002853b14d60afc0de84e3061e0b544e389fb0042053c014802f06ce076c013803102de05c401b800d0006000447185e712122b6c4ff400d908a155c3d6800d000204ec61e8c3a801b27d4301800d09b629dc0bc86808063000c3b08b83005e00044fe89f904ba00c43e5842f008e06cc4fa840717e233fa026c001009607ec3b88a0d0cd1012e00189f900462ef44fd40478ec227cc53b8627049501164fe8003008a2e340048c4500022de45fd8215001e05fc0788c0d0276011c01189fa808f2e340978000808b00246228b7915c608ca001c00313f9003606f800c803f03f400f400b80160cd44fd404193fa00041b0809b008216fc12989f8808327f4507401f9ace27ec198822e803b010400e83c28037007c00d4033806627d2013c17d004d00f616882bf05a600f44fd834506862ea4025804d17520b4c025804700ba0494022404d800a0c3c3be8a9f170600a448b89f902e20c1c027840709ca288c4f9404b81360002024c1710061010602084de808f053c0de404595ee2e7200fc01f0011010e0048c4516f2081404a4041803a0932010c02113fd00f64db89fe80770ccc4ff4039953627fa01bc6f913fd00c630289fe805f1b344ff40298d9e27fa012caa713fd)) (q (ReplayFast.packedGroup 4 0x400a89fb177a27e2000c00713ea00344fb80010026053c0088ad9143603fc0fa89fd0006039c019802b13f2080c0a582a106d6000400389f504ba0904681400380260044000800713ea053c00689f7143627f40518009029209746d280ff00062e3400b804301ba011437f8cdd184e301c622800f16f2303c5fd80f101a609ac145850b0446316c571877b000a381c4fc87e5080e00d45f8801f1be613ac48080190eea34a46898aed075a002c49b803080332ef44fd40178026309c0048c45001a00440078b79000e303c00089f5029e27dc5fd80ff0dfe316c57180168027001400989f9177a27ea00bc069171a0b2c4fe4003800600ea00ac0030f81004e0018b7e8023000c0124007800e2ef44fc400793fa000c00289fb001a27dc01189f9000209545b48021170605044f9801100a21ed41ae800710ee1eb420f855710a211043ef87fb18ba08ac13e83470a810046001800d13f6008c4fb800513f2000412a8b69004205040088b8d01420ddc13681f7195e040400a802707bd00460018c0d001a27ec0118c85001227dc37f802918be2fec4f9804301ba011466e80051a52359460381cb03aa002c6688c450516142c04189f90fca1dd41d78b690042003c62d8ae30ef62de45768895002614f40088a77002e136c06f8d130036) (ReplayFast.packedGroup 0 0x2088cf000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40400500000000000a000000004000000008020000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40400500000000000a000000004000000008020000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40400500000000000a000000004000000008020000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 77, 87, 122, 157, 159, 204, 206, 218, 226, 229, 231, 235] 0x8a40400500000000000a000000004000000008020000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
