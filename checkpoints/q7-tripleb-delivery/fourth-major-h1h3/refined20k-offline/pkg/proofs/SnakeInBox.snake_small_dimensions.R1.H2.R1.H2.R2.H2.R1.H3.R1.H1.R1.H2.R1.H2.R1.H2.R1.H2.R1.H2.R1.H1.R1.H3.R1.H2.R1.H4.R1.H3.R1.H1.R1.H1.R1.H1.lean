import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1822c457891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122894)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x121812)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123896)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x11718d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b924c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xca58d240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1181dd)) (.fork (leaf 0x16a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f45682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc357f23c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c678cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7506a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102169) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10415f) (leaf 0xb6565234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x18624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd5da4246)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12781e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x420740c815)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x120890)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c428831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb956b236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd85a9248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1422644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12689c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcd593242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x72064)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f88e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da394568a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba24c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xcf597242)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x107151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1d22a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e195) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x108175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee39c5b8a7)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec578ab)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a625c49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x121892)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11f80e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x146685286))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd259d338)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b44682d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1da39462865)) (.fork (leaf 0x1722844c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744680d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12e25449883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xced96242)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x101147) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x107169) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b635c69853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12789e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346584d)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd8daa248)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1141dd)) (.fork (leaf 0x13a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c668cb)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x73066)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11d88a)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10416f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba372)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11a804)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x123816)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11318d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xdfdb836e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1be36c6b8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3986b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b44682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x111195) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124818)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea35469855)) (.fork (leaf 0x10c175) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f6445d444391862c4c46044418e6a10f221fc835162220e221ec845107e08b221dc35d086f122422e4435891a288c5274431945a10c220bc8cb082d10c6489890b14cd10be103889d082f233c116441187b20f6c204c277044d101e5278489011a078a1f0c48909161c6a1b6c35d14ae0d441b68a55141e0f821ffc539148e032c1f3c0eb01da08aa1f0c7bf135a25d21efc86b10da08a2103ca531132081c44e43db948e0f641938227046e0a421ecca47064e01e406143d785c20b7c11342e790d20b9a1e8c2bd058608aa1d3cee11de1099e1338d468747099c6a2439f84ce350a1cec2671a810e6e1338d3e81af035c62e439981ae316a1cac0d718b10e4e06b8c568723035c62a414b8296313a1c1c14b18990dee0a58c4a86f3052c62443758296311a130c26118610d1e1308c2e868b0984616434384c230aa1a0c26118510cfe1688bc8867b0b445e3433985a22f1219ac2d117850cc60a48ba685170a2c5cb430785162e52163c2c717110b8e1638b8684d32de4171826916d50bee1718b66849328fc1244129947e04a2040ca3f0101091e12387c314a90be647f8b1912050ba613983fa85cf24bc47e42d58d5e2b7435642cd884610bc52b86250d590a1e2f785f114cd09be3de89ad0fe509ae11a852d10e61492133cd3b000234f2132c7230e4a1c9c394822d10be2184533426380f201d2014c29100520a62130cc250496309a0a5cc43188a05163188633149e051452b40d798a2095c62940d397f2034c5fd400b8016302c5fc8bfb0296002c13682d11816035c5dc8bc917b6002c6068bf117c9052e5e68a93179d035e5fd8bf9175e2a345d8400b85ce035c1688bcb04da2ef41668bad05162e740a5826304ca099c135826100163bbc7768b2c8017002c59d426184c22d22135c26f16a5099e1358b6084cb099c5b8426384c62e020a5c287171d035e168826d02920a2c1638bdf17c22f345e78bc917722eec5d78bb117522e5c5c480d704d209945b48b6b16ca2d640a58b5681af2de45b98b7501ae0b52173cbf517c90b8e1718b55045e2d5a171c26516b10b562e18a4885a32efc1278bc084db05241668baa82930b4416a826d04d209945bd8b7d16ea2da45b58b6516b205245ab42d5858e2e2a168c28b17310b3616682c7050e2e32166c28b17350b1e5c1800317090a2e5c8823517250a1e131826d16fd098e133826316dd099e135826716bd09ae137826b16a109be13782871dda3bac595428780162ce2137c261168d09b6131826916d9098e133826316b9099e1358267169d09ae135826d1dd63ba4594426d80162cda135c261168909a6131826516b5098e13382631699099e13382691dd23b9c593426980162cd2133c261168509961318b4b04ca099c7728ee31645099e0058b3084cb098459f426384c609947738ee5164909960058b3284c72d04130ca431679002e51f8b2e80130024568800a84bf0024567800a84bb0024566800a84b70024565800a84b30024560800a800f0024556800a800b001453b800684af001453a8006849f00145398006800700145388006800300045378002849700045368002846b00045358002845f00045348002845b29145208a628457290c51f8a60845329045228a5e844f28fc5218a5c844b002c51e8008844728e40054221946a002a10ec9ff0015086e4fd800a843327dc00542179282002a109c7f1000d082e3f7800684131fb400342078fd2001a0f7c7e7000d076e3f2800683b31f8c00341d38fc2001a0e8c7a9000506ee3d3800283731e9400141b78f2e002a0dac641000d069631f8006834718ec00341a18c72001a0cec635000d066e30480028333181c00141938c0a000a0c2c56f000d060e2b68006830315ac003417d8ad2001a0bdc567000d05de2b1800682eb158400341738abe001a0b8c523000505be290800282db147c001416b8a36000a0b4c519000d059e28b800682ab145400341538a1a001a0a8c50b000d053e2848006829b133c001414b8996000a0a4c4c90005051e00384c7000904de00384c5000904c600384c3000904b600384c1000904ae00384bf0009049e00384bd0009048600184bb0001045e00184b90001045600184b70001044e00184b30001044600184b10001043e2558008821b1254004410589260022081c445001103fe21f800881f710f400440f9868a002207bc26f000903d6136800481b309ac00240d584d20012068c2670009033e1328004817f098c00240bd84c2001205dc22f000102d61168000816708a400040b1844e0002057c2250001028610e8008813f086c004409d8432002204dc155000902660a98004812f05440024095829a0012049c14b000902460a480048107051c002407b822e0002039c115000101c6088800080df0434000406d813a0012035c09b000901a604c800480cf025c0024065812a0012030c0910009017e039800080bb01c4000405b80de0002028c06d0001012e0358000806301a4000402f80ce0002016c065000100ae030800480530174002402780b60012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x171612b86448b8708d403a40c18182291a065c0cb148d030e0618a46818b031452340c98192291a2e0c22f00650e361c68a5487130e2452a4387870e29521d9c3b314ad0ec61d88a56875f0ebc52b41918322292a0c5c18b14950fe60018062830f061c525418d831a292a0c7c18f14950fde1fc8a5887e70fcc52c43f587ee296210fc3f514b1079e0f38a4e83d307a452741e583ca293a003c007043d07ae0f58a4e87f70fec52c45bf92ee29522dec97b14a916ee12f8a368013002451d45b98ec229422dbc6f5149916d64b88a5481c3038452440df81be292222fc45f14b516ce2eb8a488a4b08d429245b18bb629222d7c5d1149116b62ec8a488b431d8c52843c58baa29221dfc75d14a10d163ac8a5086730efc1e28a64858f0d1419c8c19183630446078be5148e03cc5248bf917fe2fa41638bcd0b222f3a19cc33917f216845238be517d20b1c5e680a9179d135e6fb84d71bf116ae528875b16061d7a0c4c189149516a613d827d044d169e47e8b17120515c652c83f907ee28bc2b8447b9492084402980de86ab0d5411340278056009c23d40e581ca292226ac22f0ff2140426a45a591c6239c53345658aca2dda19cc339180511ce2398eb48b4711cc75945a1867230122abc557174514f629e8bb28b3f010401582928b3b29342998a4d0e4e1be22cdcdab058a36b22cccce50e56339a2c2cdf711a237e22c1c29101a20a4a2c0c6c7038e08b4002822a8aff34841988d1e8afb33cc67a8ce519ce33645558cd08af736ac4238dac8af31c545274577948e030c54780c08aeb1e243ac45738b1e1d622b8c80311f9109e4f5842714ad15be0a183b08adb0a6453d82948ad710941f8c3f915720fc22b4c8cd1192299a21bc43714b514e629c8567948e032c53d80c6875b2954121847107090cf6216815b07f90cc63c68a5085a3154c2e8426d8c5e1a92130c31b11a2294a0a5ca5506a2100c1c24149875a295a069c22f09a9009652c83f907ea009406940d7949a1bf457b86f881a701ec05d8226819b21cc43882288157240458e88fc8017159c2b480d702960a2c6208261067a0cc4005814904da0b446108c0f18462f345f280cd179a303c5cf80ab148d03365d38bbb01a62f3c5e68c11181e2ebc5d880cd0b7a2922069cbc9176e2f1c5ee8bf101a6301a198c33117ae2f945f6433d97ca0cf45f88c090016308a2b4c16118d5159e63e8c6e868f0584634428b868e159c19c8c0905160cf45f94567983e0ce46018bf917f630746088a97181d0ce61458bed17c90b1e1348bd2851709a41988bd884d30ce42b3856905160b1c2b282688ad3155c5d245678a7a2ed22b2cb730a0a2dd22b1cd2d000e34ba2b0cd67000a35a22afcd75100635da2aece27126a38922adca4b1d0e1064744447394b63ac42398eae8ab33b4412f8ed2867f3b640048eda867b0cc45ee833f0a7a09b45dc4331867a15642ab83308ab314f45db4557973e29345d0807f148d058662f8a4b18c2058452c45559ab21f746ad41e383c6293a29fca4f0c5e1e0c38e453d975e023c5d8453b9b4a36e46dd8dab1b5a367c55e8d968a6f08b429ac24f045514c623984668a5f1c9c392843c8a571bec52643c3909e08b2105ca55041607bc4ba41a19cd60f0c7364169949a05a411681a1034a1bda293c6a90a3e05a411645238a3a1cdc2494521912e294a28fc6a5033a1aa228ec73b0e7e10f228dc2d9059e08aa28cc7910c521a920f6c1ed149d0ba652c842305d111ce239851314a9118e2318a5a8a2f29242c785158f121742289ca11149900a614c802914aa0e341c280f5012e08aa288c771148e292c02180c48a1f1f6c462450d94b210340ae83f28a17010c52545098282078a283ca55080a0d4c1c244f587720eec11544f186d60da411344ef949217540b985d089db0f4414944eb9132294a274c97314a911f6462847d1175139e73589b11cd9139647288e90459138e4828af1120d1386091847e84ff09fc1fb44df94b20fe455d83f2871729541dd8123071507fe67281ff19cd13766e988851ba9136e3fd822889af238446d822c89a7326465740e781ce2922268ca5906ba108c26244cf9142294a266c7db13d211da265c8c515ce230a264c6290e29131e4cf8b1113450b3621682cc898b0fc452c425b9d36096c74e44c38c4a08b2260c9e70fa6299c46c88c488fb05dc23e44bf86a2119a25ec7f7120912ee7358e6d137a26fc11644b9949203a610880e8896f03a452444b5845a1eec45044b39266110a071ca491516038a047c08f0aaa2922258cdcf1bc5096671882591c65129e75d84a6895f2afc23244ad8e3e293a255c35108bd097612e8ec4894f0974761430d861a294a252c9ab1352299a251c9a114ad12862eb8ad90bb1127e36d860a892f287c24b430d861a2acc18743bd9cd60ef4736449990762b7441c425d9d7e097476044978c5e1c5224ac92f1185124e420884314cd060e0c1822c89171f54418447f87122acc1c5447d842608b20facce503ea339a23dc143084a06a223bc833162a20c2217c42f14a511d612e8498811f023c2ab8a4e88c3118452d445784ea09c41134455845a10f43e7883880ff01fc29c8a52889f29541c2838d012e0ee4115440984f21022226c425084e1a920ecc8bb03b22302225c1430755111e31586a4888b) (ReplayFast.packedGroup 6 0x1bae206804305211ba611486cd01a51b9e31385f68dcb06ac24846d7884e087a0c8ca4b03162a640c846d3884e108c418410b86ae1b2a084c10b02122992368c65506891b3e4f4826c8d9b194c32882288d9719541f946c182ba089a35cc7b10f92178a35bc7810f1e1292293c4ef078a059c34244c7898e295a0e9c831106a074c29346b585262ac414b46b3845a10f43e8883a8d6318642f746af92962534114469982b6292a348c5470e4e1a1e2568afd0bcd1a064a586808d0b26b44d7822c8d031edc2b9435587e62a8c1fd435386a60d5233fc2370b9519f622e867b839e073411346798076144a33bc7810ece174a33ac2050ba519ce11c8227023e0d6c0e68671827a171a337c36706ca089a336c1ab035e08aa289c243082a0a4223cc51308f229520b2c03902ca1702335c5870a4919a63ea85e28653245c1948a5283a3245c4888a47081a010c14941b9837207442ea466794a2194c2ca834485d3100c52c834905d1032e52380cb150e0312332c40304e60fd2331ce4d1cbd0e7e7208e1d073d19866fd8e0a8cbf375c6f6465d9bae37a2305cdb11b8d182619a8d9a8c0f361c6cd45639b0e36822afc5630abd18166758cfe8c0733ac6824601872233522c0ccbf19a915fe65f8cda853f0a7c657416182c2322a2b0cc731915156e0b08c848aab31cc642439b86f615fc6d9437b866a15846ce43358aaa0cd41bd839b1aa115562aa8d88866b156419a860b1a2d156629b86091a0114de24f860719d9127e1c8860519ad0e461c8860319810e4614f860119610a7e1ba83911935018e00d801d000629241f3804f01ce0a7c031437582c20dd46434263846a004c1eb826282c30d040b08c7488af056c5254033801e0034117805508ae00ca19bc93d066d124616c884d10ae0b3c29b44738d7e06fc2c044398ca22534125862b0c26127a17dca3310cd0b7621c82dc849b10e4126412f892204ba134c26917fe0bec2ad8c16868309a41a085591801096e12d84728c1b1834239461184b6184232dc60d0c2119667348e788caf399c73c464f9cd239da326ce671ced192e7238e588c93391c72b46479c2a14f2322cdf51c0d190e6f98e068c8337d4702463f9be6381231ecdcf1bc918ee6e88de28c73369c6de46379b5236f231acda91b7d18ce1ce8d9284cf342c13346319a1a099a30fcce319ed18766718cf88c3732dc665400b8016329a30bc00b194909a630b826917a9185e5e88bea867f3b2419f43999d8e0cfa1c1cec91d990d1e7638ecc85170a2c647430785163232005c28b00163242163c30718ed0a2e30b834707320e0c163828b187d185e1838c7a8c2b0c1c63c433f9d960cfa12ecebd04b911ce75684728c233aac23945a39d52168a307cea70b45096e742825a8c1b3a0c12d45659d0215922aece7f0ac9155e73e85568a7b388c29e43a39c420e8a12cce1f04b21574715425984b238da2bfcd990ac315546c2439d9aae0e721cacd5507290e4e6a983928abf353c1bd45558736157c2b08d4d0aaa35722b0c5611ad5157e2af8d7884cf347413343799a360de21a1cd190685158e68a83348737182c1cd85631a2615fc69145638ac634c2305ccfd0c1333a4303ccd30c0b32f4301ccad0c03325c1c8cc8306eb05846384341982a0bea0b0c55b02c20e441ba8c3718260d020b0c16118c5156e5fe855997a22f9a171cb6505c50e9e5b182e2867f0e9c19f85591dad0cfe19f8ede874f0e9c2ad85591da9156e19f8edc84b7096c74c855b1d1d096e12d8ea28acb159474b855b1d19159612d8ea08aaf155c74a855b1d15155e12d8e9e8a7b14f42ae8e2e8a7b096471d43a38746157471643a384b238e21cfc39f0aba38a21cfc2591c690e761ce839f0aaa35921cfc5611ae50e762af8d80872b0e541ce85551ac50e762b08d70872b157c6bf439387260e542aa8d60872b15846b743938abe35f21bdc37b072615546af43938ac235b21bdc55f1af5099e133837b0afe34aa1bdc5631a710de61d183790afe34a21bcc5631a6d0d0e1cf83430afe349a1a1c5631a690cd61ce83350afe349219ac5631a650c1e1838395058e30ec1bd430782c2319a17dc2fb07260de41a18c3885f7058463242e3866a14f42ab830705c60bec2b243638c3e29321abc36314ae0d5c4a78a548bff3a442138e928bfb386c70c85fd1c320ca470d45fd922e294a260c9e109811236244848d0a1e295a08cc24b02c604f408c457380021ffc3eb87ac865f0c9c529832f10d22272270ca510f1215ca1a7c24b069e047c08c4075846a02940468074897f296c23884be869b29541dd84e08463000411c834d046109be002826e887710ec52d45fb8d7e06fc6088c0f0bda16040808a4687e30fc452c426b8b261b7413545f9949a1bf457186fa81c7038c073447f88fe2952051c24f014511962328a5a88bb117452d446788ce296a1d5c3ab14ad17de38e8a4e8beb1c6452745f18df229322f7c6f71499179e38d8a4e8bcb1c5c52743098612294a2f1c0010f5917864ba8a548bbf267452b45db934a295a2ecc99f14ad175e00287f28bab266c52b44a99346295a12fc25f0951031e0638a468ba71d7c52845d18eb629422e7c89f14a5173644d8a528b97000411845c9913a294a1c2c38514a9171e125811886170c2c52943118622294a187c30f14a5))) (q (ReplayFast.packedGroup 6 0xa4a461c8d108e922c620184ec824b049452548ad814a029c11348a7864a2992451c5830b3e08aa450ce011ce638447318809113f1fe472947718ee2292c0ae886e8b771dbc4e885ba913b295c21283b091370f2c4d88a56913316542c98228912f294c120830a81c3037c54780e0912b24bc45d48938ffe17fa185ca5306222a1c185488d8f0a15e2445ca570bb62bec2ec4889809e038a03fc07f148d21be525840d10dd221e3d480030455214e4298a5090df010c0c444ed84e613b2433c04d045500a652a824300511cce3ec85e2899b24bc26645978b2e1ccc42f41e7949e07ac54581e690c7165c39980c690c30c9c375485f948e00fc19380c88a1f24bc287485d86522444184484f8b2e1ccc42748538f06199a399c58f0e66291a427ca470ee2292c01e80c49073292c092818c904f1dc40c54823826a05742e3459182460eec1c74125824a0d8c52a40a98152164452448219b2e36d46db857b1b06181a3e1c5890df501a606180690189071e6498c95037e071c1154095831202540c547998a060f1238fc0ef01e22992324c0f7045512ae52d847109550d0613483410f4e2fe2323c28f15720a5a2ffc9370b1e23f22fec329127a241a1dbc25704590e9e2dc8af10b410a7e14f83a70f310a7e52a83a71cca19643f2871e808b17fc6408a47008a2f94637829e87470e9c2fe87c31b4a18d4258863f0c8e19241db8e531c8a0e8c7088e011bde377c29d8dcc903f0e9c1db481b874e1c7a306c3a70c1918562fe8646873f1f0c2fe839e8aaf0e9c2ab42598bfa09622afc5ff0c290cd63a7855e85c717fc3a782e3066a36821c9c74f072514de2ff82e30a6e34121cac74f072918ce3a78632858f17fc163416185c617fc0b0428b8bfe0a2a1bdc5ff0e9e0b8c1bd460985c617fc3a786088c0317fc1718600893f17fc171849e87370b8c2ff874f0736371a2adc2e30bfe156a2acc5ff05c6156240bc2e30bfe14dc67f48158bfe0b8c14f43758bfe0b8c1ba43418bfe0b8c1a042698bfe0b8c13443918bfe0b8c1c88cda8c37002c30d465b874e196a12dc3a704b518461d386108acb0e9c2b2455d874e1572325c7c30c9520363e18648901317f41d1453d8bfa385c29e48078f86390a3fcc7c31c891fd60a085c68aeb15d452847f38692295a3f8c57d1972330a39ec7410e7a08b23f7ca57045a1a143e884a2818f032453c80c68fdb173458585c88fd736ac2488dac8fd3140c4f4883080ff01fc52647e78a9622fa3f2ce731cea139c72e8e608fc739ac3d48e6c8fc30fcc563821e8fbf0ca448247cd857e0b0453247c994b210340ad83f48f8f0e9c73287970cb218442ae87bb84ba183c25387c08bcb179458285788c2f26c41e68a56860f1edc274400b8bfe185c1838c810f8a1eec0054307860e002a3e2c1b318d91f0e52c8e3d06ae38fa2ffcc330bfe30cc61a8125149517fe52a836318690e9e2ff8a5885c7292c1d3804705c51f06767833e8f770b1c14547b98b12153429247af88460ff23d6c42307551eae31186bf0d591ea64e489c704591e9e60880f3181d076e0ed84a88b1b16242c682288e271c4c52747a580aa1e8e01b85c08e2b16cc0a785ae8a8f293c2a3871483df08240f785cc8d63293439286b08a57293439286190a5513e63ed89a68417295427c84ff045a08a4309820a8be308ec3d041a38b6e068c2f847a184a6172a3cfc03b0b81076e0ed85d48bd317ac2f48a66839710141f9412f825e072a3cec42710691e6e2a987208e8722ec3a188c502ee08b23ccce650cb21c7c3cbce731cea0ef472d8e608f2b0b64147478d9cc239ba398cce50e62339a134cbe504d101161d3804505c51dee6c58d9e8ef339ac4e48e6c8367324c0d98c948323292c115866d007a06423bbca5702922ad41d847758a0624ec0e988cf0a9223023b9ce4f1cc10546136862f02a11db664986c719291dae65d8cc2834b293c31186ad034a12b23b4ca4f0c4617dc0d286ac8ecb05d4116473381da2922272cce50e66339a0c2cdf709ca37e20bdc18502f617220bec4cf02fa13aa051c08b01451d8e41a8b0f106d1d8664986bf19290ede52b8e5d077a19347318e730e3d0ed61db83b48ebf23140bb88ba8ebb339439e8ce68eb70f9c062415182a21ab2394c7230e511d662818a488dcf293c39286e6820f30446078101020e08aa394c72914cd1d5e6f78e008b8701dc2e147519c0238423a7cd49048a352a3a4c42307f5095612a85ca8e871f3c462820910751cfe39b8417118103ee07d8a648e7710f411687398f9e20ea39bcae70a961c42397ce530e5b398c739426184c208aa38fc65b0aba09743078347094e0e621dac3b514c91c76393822c8e37330c66c435586aa296238cc52d0a491c5e28184cc830729242a988c103b2060c2d947158e4e179a389c7270a96179a385ca4912761c2a388c417045a1f3c462470b9492154c28185ae89b313640694705949e188c39285f68b6316c457283c4896b294c21784170a6612d237fca59080a137a37ec40506791bee2a785248df314b42f746f7949e18bc2a98a1f0af111e6509847914a51bd642a885114cd1a463488a4e848f109c10f4245848e091452943c387861cf43a086f487871ce43a087430e7a0f0c53346f590a608b2379c427085a20c21b7c36f06fa119a2b9c7b90ae5) (q (ReplayFast.packedGroup 6 0xd523f8ca4f19a233743f849d194b6274422e4a099cc2281e6fe89a49407010427648fb91f623bc2674a01913e398a4ffc7ff100208a24fac137025a1a144de8a55080627d246ec32711b927de19389f682972954121814a8d83057c36049fd8c0e27ee3028334916308ac01f88b093f3295412189f8808f011c52549f988e20e324fbc03f053520de4f487d11002140441b49f588e2090c1a8838c83f333940fc8ce693e707f465c8ce7198623b24f8ca4700fa0c9c06348bf93d629245fd87a706e922f645f8b1f117927be11488e90bc50d061a089eb979a02a45e749d9998a33644bf46df8dbe29424ebc503127620f24eac8071b45274e238835109562aa423349d1958a118a4e7c6db0dba08a2290ca530a422c742e649cd94a6244426749cb8aa6231a4e4c40d043d270e24884988953128c58984a88def293c3c886f69383291c076899c937336ac28d8dac936f36e429d8dab1b5a26046c5884d11aa26ce1a18cef1a0526c66d583b71b5926b6054832905f1269648f8e4e9347047c1c2406d861201b4188434f82820d3a1a1c74f06850cd63a7833486f31d3c1bc46318e9e18c2133c74f04cd0dee3a7837a8c131d3c304439b8e9e0e6a3adca47012a1d6a4d0c40314b11e76211879c933f396c52b839d1cc60a7c32c8e4f1036392c2738e7283a724dc0e9425f88de097a4ceca47007a032a4cdca510ca213824ccca5906ba0fd24cbca5906921cbe20283f48c77362c6d2853b0c6a373431d8ddf0c7e37bc49a8e010c9a253c397881a8ed733cc2be85990ed5226e44d861704550d5e1ab8a58932b10d424485de93271cf45264991943e15444ab47698c4a1aec35641a5949e06945738768931f293c3c186e1045218a425649858f9e232c265475d8eba29324c1c5030f12147a4c0cdab10ae36b24bfccf1197216024bece491c9d25ae52c896b0d9502e630b80b88e171c2c3c88a4892f72004280883092f3295c2ea8b210bbd25de48887f709c525d627d885710650e5e72d83971cb91d263c8862f0e41134652c874915421342443c32912221baa05cc89b110d024e52b87ad0846024c1d940b7816e02e414849738a6610ba221c4170ff2152c221497194aa052c201896f812e0e324b6c54f0b5d1eb63d68a5692d7103452544bd925e12f24b4c08b1245259e3b3877f0b71229e19688a692cb295c219844a8e9f34441028d0e85171d3c14585b519110a2e1458ca08b6b324c64a8aa7190113a62da8b2109d117ce3658a508bdb17b42f9822c92c729443c186550689258620182390521257e3ee82531061112e52b848908951ff63fe84d88e930d743a447a582be1e924aeca47064e010c2bb4263915a098a36fc6df1499161e2c3858b045125660d881ad14c9255e45d8b1b117922ae63785611496327464f81b3114b32042aa45c994a6245c2e4488f9436002230fc5030c3d21f648f880d8b0a37f23fcc417045a1f4c462461f8f2209b230ec61f0c3a33946738cdd19a22aac66746e5914a22ac47e46b791ee0efa2d6c16702a616b21b1ca4b06c61864372818c8a4f292435b85268c9721f4122888f10c2200c47f46158c2a192a29ec53d0c950e4e29e880c86870d0c1c9474f8516328a325c7f90c950e763fc8e5484b309646fd8e0e872b0e543a7839d1b2925161ca8d90900f0e546c7425984b2201a404ce131011123e511848f149d08165258205148d239609589448147008405140c9948e03b445680c8874f0e9c52848238236208a3d2c0a70f491fce52c89ef13d21fcc1fd4573929615ca33bc67714a119ae36e852d0cd519963328a5882cb09e40b2456f94ae12242b74263801a098a3d0c27b0f410d961b288e48f8721e43e143b7909a146c42b83b691b339ac73681a111b11fb63f68a528a871b6429485430a49150636e85410a5219aa340c8710d010ba61748a5884930914124408180fe02022b0c55f0ac10396524808b01c9250e36c89428bcb1794527435f86be0d84113495594b613c422f495394b210244a8c40307e51e861af87a0929f384440449498a061a924a2c94514a9251e02b85c0928b1a1430c85e086b30d641ad8226928714b447340a98152291a4a0ca4901ca2a0407349358c2a2032495c4e714ad24a648782d714c9249e1ba881509a606cc6404925881a1f3446843218642161452949239492039454184b6924337f448fc8071c1a096248ec9c11cd91b8637186e104510c866fb83211bf11f96010801f020e291a3e0ca551c92393c73286590cb609743e084a70c1e1f942ae491b90f624bc2d347519bde1d444044915877a12ec52b42d79b560b5c6d6490f9b5a0b4c6d546619b562af46d6439f8cc20e7a484c87b11f923e652c840d11f1136e3fe84da91f319541fa4835926e140c41a4739925e1ce247bca2f14a123d652489370b5d17d60798a468bcf179c57c85f488f311e452643bb94ae0eec09d8776818f031c52348f381b208aa478ca4f199e1664476ccd919dd0d065238be506811cbe3fc872e91d707fc0fa8a6481470f9c05140cf8756033c1d84497892e293a474c87710f208a2473c8790aa21492472c2df11c708dc13887a091bb00e4148433981de03c419c83e68afb33d42be8ccf19b112862508a488e6308dc14d44e58e62139411648d98792299246acce50e7a339a468c295155e) (ReplayFast.packedGroup 6 0x327c51f4a7788da29da575caeb14a92bfe57f8a5a94d32c1452849d394d229422f1c94b0bc519a6435866891cb274c52d486382622392411c863148d028e00f80a28f7321cc3dc451d86b614721b0c361104504a60928128934b376c4a78deb113e37f44d24aed807a03b40d7804d07f10cd6576833493af292449d850313ae260c277843c9623293c36a8a4f143e132c22185690efa1b9a587ca3b14d50f3e07780f10e3e03ec4cf83cf070d1b8e52786e30aa21e0c24b4889949203b444447698efe1da2446c4f7078913ce316888c89b313cc26c4acf9822303c56781068ea3379c3a849b5936a39b2446ca4f0aa62232254ca57135e18842544b0d840a174238cc5510e311e5602087949617105c2464817902e0cd254dca9b1cd52a1649a8e011509179667d8a8683d7293c50f87830bc901960f1806503d5298650c8a609613151438c4a5d94ba14da582c7830daa0d12580ccef0c052b5e56b89d895d3379c6f54537882e1a14574822c868714dc1a14aff88e20f5c51c4afd908a13ec41e4afb836a177a396c94f1cb6295c52a8e4909ce1cb2575ca5b08e228e4575838495f3134c2bf4af58b022bce54584d295df24bc4bd44b3826212ca576ccb9102d2bae08f83d695d31f4c3df85d694f3293c50f85530f22179631785e4831f063c53c818c915722ac51f4a439b6e290a570c5110b712a661da8a9895bf32e4526860b06f636ac6d68981109a235256cc0f114aa0d2c4cf844e95af17ec6774ad581fe0a3a54cc99f070d27ce269800513e6071a29ac4d30a6a32521c6cc93192a1d840df87ea870f29541c68a99070d26964d2881a925b242c49689068ce3055c33840fb94aa03bc07880fb07cd2b4e07681af07f12b4619a88d50eda205a302c6910dce08b22fdc59919a114d663785fb14950f56302833487a739ac73684bb07aa0f4c29a4acf800a17b2566cce50786339a28ec1570a39037e10880de9597051c09681370fdd20866688cef12fe208446a4ac587a60e3253ac02d018506b60d68a7495870e747314ac19b5621446d64abd909a0b3c55dc335151618162d18604956b2a2c24f4ab38ec21faa558cdab1b5a260452e48218eda134a07dc12301f51986521866110412abe6cf8aa4955b02a41a245fb89a6249c2fd8c92955738046ed894f1bd614f4490829e91e7341c1bc489b9cd6226c736402b805623ca554cc9d147d2a9e2398c948f7314b43dc4aa59b6a290a551c2870d090ac615482b10ad91ee636c87b8953b374c31d4a9b94fe39b2544cdb90c7e28f449a8ddf0c9a37bc5444a9789a633124a4c7891291168e2698580894f168c25349fd93fa182a54ac6071362182a549cd8d1b3d2a466f58a8f9b6a290c6ed4a8d8d0a128a545cc93192a071c1278206951322843a74a83913e3a945414a879a060d0a542c94f0c9a227c541ce631ce62a062ae87ba8ab3156419a472d8c9a227c396874e94ff0f4c1ea822a94fb39ac3d48e6c94f7213439c4a77949611a44cf895914eb08040c54a7380a6029c0b2451d839a19c2220c51d088129c652b8627137e177a537c001113102de054858f01c602dc52440398072170205bc3e7016e0252536c08b07a11ff627987fc94d708a4335c54f0cd529a63c48575160e0efa2a4c6070c1512ce09384170a9212ca070c0e11491298e67281fd19cd29863c580088deb36ac37a8dac8fa31f44426883294bf1f544e147e7919e1f9a4ddca1514cd05ee57e817a8cd31edc334493f98de249a35fc93f001105ee096813702f504ce0998a268bc71edc3eb85e2898f13dc11642078d7e1b1c116417b94ae1a142ed84c70fa2189c116415599ca33ba0a7c14f02aa1aa2024c20702f608b201ac03500911826304860a936b26d44dd8a66937b26f41164a5d909a08b2522c1510459286e434892f1209212e52d84690902119a384c7270e4a1ca4425822c8e0f1c2438385d48c1f183c2534a138fb620ca508c4290f9927ae52d8469090611924cfc46908da29924bec7d5093118ee5098a1b0c75207e50d899e853f286c1ce829f103e25f2493ca1113d6249a3e0ca1b0f81206e50d829e8f8f286c3e343a39426286c1d1404593d62844022474f9436206a305ca130c150b8e50889eb0e9e0b8a29bc9eb142214da31eca130c7912c650984b082c327ac0b0460993d62844304460193d62844300449f93d6284424f455b93d6156a2acc9eb1422156240bc9eb1422205a40ac9eb142220521bac9eb06e909a64f5826889a728442694391942227ac1c8461b9422186a005ca11001632dc666425d94360972253ca1b094d290e5098dca9483284465a4a3f942232ca51eca131b9928ee49d852389fe20c2220c5230882124a024c0490b8128e652d84671552117a51bca570c4a26bc254471d8dbe16aa2e3c7250e390e6e08f85c6820b04cc2e340fb871203ec1c2810507110dee5088a1313d60dec3058a2307351eee50d86110f751ea644d824f0f5121f650d8e490cbe380c4a7889f10fa1f02301c603068528d652580431467292c08f841503111e6652489370f3128c62a689fe945313bc0e94135826a289e08d85c6944b10541474a238cc2365a50dca1b14ae3adc5108eb894373adc2478eb89427370443d8dc28e57337c2be41fd8e5607f45274671823e19c2508cca90dbe32aa506ca59081a)))) (q (q (ReplayFast.packedGroup 6 0x29344018a4b081a291c2b682b1065d10be41c85b6865f2b1c1ab842714ae1f6c40087ff139e2c64153897514ae10e451b89ff161229720bdca5702f62b2a07dca4b14b2200c5288a4d01f6295c21c840d141e109c52386eb10c215b4443832f054e295a197c7db10022c643ff89ff056225d44e7826b0a5a2c24197842f0d0a22cc331c6250bbd045652886d50f06168207dc66314b202dc5268de70846365c210841b0b0a292c4018cfb1b0631bc163828b001632e4663861d07063a945068c811912103452886cb141e39ec213880116321ffc4e780fb0ffe20044e78b19141e109c3c18821092a0454295851f16361dbc3b388290d7a132c2b48a2d143a002207dccd119ba291c37588610ada221c19683411c120c946e9855511d628fc6798cc311e6336440381551b462a1c31a89b71b1612c4520863f1bde38044a7853d01f6104c21c87db054e39244ff897504d614b4584842f065e13ac34286251166256c27c4663816e292c52c880314a228345278783149a1b5420686cb084e069424a866292af1f4c4bc44958f062c644108629089a13ec4148737082e1252410c7ff13e627fa3e3cd83154a290c6d58dad157a181a382ca49146223d235dc0950921198e52b862f1639055641081548c63053c116460b895a2b9c38245ed91e22a1a272cc110bda303a23ec6bb0d7a299a209cd971b46360c51f8cc319b233bc4db8a871482362c6f78d9f1c02269419dcaa5067621346d640fb9b2e367c14f80fb123e36ac6d68dfd109a37ac19d8dda874b3a942c2845d08be10d41d287130e0a2ac407d8dd308de0bf21f1c41315a90f761348554879f36e4520438d9bce197216eccb9149a365c6c18c6f05ba181c56889fa8677365c6c18aa5021e36ac6d68581059e2bca19bcd971b0623cc4038da30c6a12c431f8935150e362c29d8d9f148237bc700894f113e206c727891f1bfa37ac6ed8aa5148636ac6d689810c0e213416784e515750b766c18c6f1496182c1c68ade81f7368c6dc863d0c7e03ea16dcc110212303a087caa51486260430388d513f503ee6cf8a41154a37bc55540b7816e0a8c52840b79d4a360c52c8cfb016e334463782c70516292c1ee80fb1972331c66e810f09360fa4523856d01fe293c375832511d633cc479880710c2374c443800b0c3a0e0c5268e4b14aa294473d8e0911ee0b6c52c83dd0562291a16dcd9705f2368c5f2858f0c6a0d0445f8a4917f612c42b08a3f0f4e249c66189d90b0215fc54389fb136e362c30385631482290c6ed8df10c8a24d416d8de71bd50b6e701894f113e1f1c727880d123d070e724866281f703ec52b8a5914a20fa447b8a4b148e221c52682a705f103ee7528a5101f624bc4bb40fb94b2108c67d8d9718de0b1c14584251902322447b8a510682155451f8cc9016e1fc44798cd1148e292c1f4888705f2163c52487a717f601144ec8a87128a368c6628cd9021e0f7424d8e091cf629346c189b710c2374c5208d8b1b3e106c52786eb064a23ac0e189fb0c0e290c6ed8df1001618741ca86350c7a15b42c98585125e190427189ff08723974700894f0c2a379c07d42a788722c5a0e1ca47084a1e9c0228cd11972160207dca411bde38044a78a431bb637ac6fe891f073a398c3188658816f294405b892f12ed02de52c8a4b07c60f7459088f714a202dc52383e9110e10b417c858f1492043c24d841f01f602a452a81c3084e0fac375856d00860c9453b838712e203d452b8a1f125e1f6c53889570e7e1244047800305b6250416e833b066d02de47b8a591496293452886d507d2291c44381c314ae109c3178853054e29641f183dd164229440e183e9148e126c1f5810f016e24bc4bb42a794d223fc32887be854724bc4bb40fb879e295205bc5931496221c5268a57084e15b423e8a4b008615b42c78a4901520a8c15382bd01f602dc59180e688fb295c3178a1f125e1f6c27189750bbe2c6c0da847c9647023c0f54b218386295c52c8a51084e0fa447b8a4b148e221c34082f9113218b458eca57143e1f6c4bc47bf94ae287c4a181b90451013e02783f88387296452883e3084e0f741f583e9021e109420d81c314a229343df892f12ed070e0e1892f12ed070e47b8a511496291c44382f90b26126c3758043064a2a64100818b03862c6c497890696371e0c3ff89ff0d9a18a43564a999532295217eca4705fa0c14235871f018d1efe52c88f714a2291c52583e9110e0be42c987bf0d9a1ffc49789068f7f296447b8a51148e292c1f48861110e0be402186d50b261e0c1ee83eb074e1efc4134b178d0222623dfc4250f06109c3d58a0f125e138c4ff8629089a1ab427d8417085e133c29987bf040d2c566f88e009627324c0e18c94880f073c2034ad981d603bc0768ad8939b24444e68aa795c6173a32cce4914862c146f78e01129e227c73187c10cb2247c32d8dfd04ba37ac19f8ddd0c1e182c2ae8dad130239cc16c8a7c93e722644a1497f837a001a203ca4f0422101a410ccd1149e20844f9897e95032a9c64940b99cd602e47364a3d9926081c64a4631877a39cc32c8a8084c718642e240158026005413143958c620e52133c267072918ce31886328707099c319425d84ba0e0a1a3c25d068d18f651e863c960b28f46f04a41947a377a145c28b14810de66848378947f) (q (ReplayFast.packedGroup 6 0x32e4663861d1902322405b83f31006137c1a08555147e330c66f857d0c6624bc7048d970b0a39ec52684271c96291c5f2804314a202642718de706520a3c53d86bb11aa0b6405b802d14aa0d443388669086d0b6652b8e5b0fb617ec41d89c314922fec16c87610f4e01141e98391093e33ec56b860313f623cc4a28d8b0ac6368c29d810f0c6a18f4582863f1bde24d4700864d129e227c7318e731d4a1d3a338ca47071302dc0168a5506a21964525840509be0fcc4978a4f130a200c52684270086294404c83c309c60ca414786bb138612442e387370faa1d8c1358501131d026652a8a4b02460e2404c818c8cd3073c0e689528cb30a8c528434f839a0d3a23cc47914710f0e52787830daa0f0a2c3ca490a0624ec305870b0a32161a31dc93b0e2d17ee3ed893b0fd10d0e30185fb0685188e28184ee8c171e2432886cd0b0e25b22f1c6c107e5167636286a88a3f37f440444ad94921e2449b8a28891b10f441b822c87cb25146d14075839e01d212fc20304bd0f0e52786230e4a182a1d2c49309310e3e21e873b09f61d8a1b1c23509e10bf621c8228850728b449c888e83d32b9c256410d8c5e0544356847d045900b652882a3005903ee49a872c805b296421380b71b0639ec07d8a51148e29344ad83e507da00b4212841f085604345258043081a0a3c48b892f09c504361398a570bc6139c72d8a4b0366382463782c70516002c49787db09c620c441d891302a62f941a085611552332430e8ea5021a092c35e8b0f19720b9c5248bfb198628b43d3892719be15f42bf863315ae0de440388550fb616146f38b1104220734338813d023233ec724811b150e18ec28d84dd0116132c1c7410d84e624bc52b87db10760b4c1678a4b081a010c1b1883102a629ec1418277081208d41d28a4b115a1d6c10282010406299417e8a4f042202340e7848303d2043423243a5949224bc52b87db107620c40a985e309fe12cc58786af095229721c7c48d03c50bf636a85c70bf10b763ed892f087227ca14fc57f15ad06fe29586b1040a01fc2bb41698d9a20e41144097840a0452016ca4b148e010c52c840d14a203ec4ad8273125e138c194828f07da0f945268427005a19ac41a85030f1220c43ee87db0faa295c366844d13061aa43ba81450922123c0a481bf012d00b66f38c6f058e0a2c0058c811912292c52c8a4714a203ec4ad8273125e138c5f283410aaa28fc664861d084e010c2068329051e29ec1f18a4d141e39ec6c180b714922fec3d3893f198a337c2be8633005a092c0b480fb14a2292c52c8a4712b609cc05b8e7b149a31bc1638c811912010c49784e306520f8c206828f17ca0d042aa8de714921e9c5fd893f051628fc6648cc519be15f46c1800b0c3a18cc016824b1d4a0fb465c857f15ae0de44038d971b4618d42138a7b122616141f28a0f1c12108414f82dd18de0b1c1458c8119122f941a08555147e33243d38a4b127e331466f857d008632e42bf8ad706f2201c005861d0c66365c6d18635049629ec497858501522bc415388991cba1f5441d8975059e0b4c46a8a8b0eb6127c10082030c06299467d8d8b136e27ec6cf863d0c0e043c31f8b051bde38044a7853d0cb2047c234838e85bb0b9c51682dd0daa250c3c182fd0faa1b3428f822885fb25d426588830b390b767528d971b46360c5278cd1091207340a08cfb069e11940f389b71c922afc31e8dd30c7e24d42098ce711aa0f0c1d2429f8842360c63782c7051632046448be50682155451f8cc90f4e292c49f8cc519be15f42068cb90afe2b5c1bc8807001618743198d971b4618d4125842714f624bc2c28ea5053e3a9463782c7051632046448be50682155451f8cc90f4e292c49f8cc519be15f42bf8ad706f2201c005861d0c6629ec4978585008602a415388991cba1f5441d8975059e0b641698a7d11aa2a2c3ad849f0402080c3018a650902212c2338e4905fa2a7214fc05f149e333c2cc89430b02180c67d8d8b136e0b746cf863d0f8e18fc5828ddd1bde37ac7008dfd129e247c29e829f0bc628c20b4ca570bc60a9c3ed82e7107625d44bd89cf045214b45848169045a189433446bb89f6215c3b14097812e0632334c1a30e9a1d1c16a451f822a140410287630a3e1aea2cec6b1082d0e9627d879c871f0ed41c7405f839a10ea016ca3f198a09cc497827707ca360c2138409046a32e42bf8ad706f2201c5558d971b4618d451f8cc5008624bc2718329115a32e42bf8ad7046a16147048d83084200b4170802f00be374c06180c7019212c41028201040603c4075889b0c7e1c7c67d8481150e26dc5208def1c02253c29e8cfb1b063a94232899f021a3924672863b0826397466885e3134900b649784e3065238242108043197208d44978d97141e109c4c08a4f199e2aec36a85990f06160457886031b160e9401680c3018e081407581150b3a19a255dc043197208d46cb8a0f149e333c36a85990f0616043018d8b074a00b406180c7040a03ac2ce86690b712aae52b85e3087228c63ed89f392f608a24d2c2a70d9a04524c0c1cf087519a61db86cd107606ec334495b949629645238a5101f6221c49784e2907314043c1826c9053025411546bd8b2a164c44c86af07331edc39941db8c5e076a1a3c34707310cbe52b862f163903ee5288a5901f6) (ReplayFast.packedGroup 6 0x25a603e80c68f1b16a43c6495b885a09cc3e449538caa0fd22e1c0870b85250e52a84051273268c52a491d933a05e41fc48e7885a1cba460c5510c5e239c37787208147028c0f981fb14c922fe52886cd09c1228621287c8903f207c52d485991ee28e2412c20512ba292a132c82510b2099244eca47064e01a23b5ccc30fe2337c3b5432f94ae27a419743918682157c6448aa9198a0e4456b8a4c835b06b4525488f9ce615743dd45258dba14921a1c49f0685205e668881690b726d473540df9492023406f418f831e292a336c2410cd9215e5248bfb0f4e156a424ca59069210941fb47bb8c221eec3078a2f068d0976499825c838f071c5254337866e296241cc2f9120e1c5e3ff889883871c5c0e18e70906f1b0420683fc904b1ca442d8264903f1224230480989ea09441d9453b9bce161429d47e794920f9c115808712451f364b78384854721a415145c1814e17020c1c93303051f1e258863e8f57286435f41838e2a060a3c9c15b035319b40d4478d8f4a089a3bec8691266180a1ccc94b07311d6650f87e6878b0f1427786708e9f247c5488dfc8a77362c29d8da5148218d46f7863d0c8a2a123a6c15b132d1d1e15f829283e307c43e6473f926e27fc055473b8b26250a397c15b0e5d1cde4ff82e68e5b24cc2c785a68e2f295c72e83bd0f191c2625a8417154d0f7e1ef8a6a83c7293c10881e28e0b1df42dc46c59cf6157209cc13911391aee48e8e6a8d0f153c45d436386c627fa338c9a913562a8a334c15b139119662e9816f11e9117e18082ef08bd078e52784890286078a301c91109b624122ceccc311da2a1a19ec40d06790b463c282d08b0f292407589688afb0d441fd429f9972330c14f8a4c81cb292407580e48a6b33bc1bc44f38d9a29a2215c42b14b112b65278a1f09e512560cb882688871a1c527442b94b621a402e4427884e296220fca4717ca22fa209cbe5181e249a0c8c01b003200740c843e39b7218f21d1c9fb0b32293219fca4d0c020cfa1c4c57b1b050cfe2cc89fa86770d4437f433786a2254a16cc8490e110b563c18a490b1e140c28c87050959025e3c18205012e2bc42dc42d3824e0612136ccc311e109762a988c08407105c362856883af13ec2ce8568836b24c450e8793001103e63ac88f4813329245fc85348113097419f405d948e02dc525805d02b603e40168a55084a0d440da851d12a610141aa8803085a09dc52b84270086294404c87db125e20ec37984e30a0a0ca414782cf0a3602242fd8a49042222b41f384b6836b291c527802d14aa017421280f9016e292c202835106aa200c52b842d0856107c0ad84270086294404c87db125e287c41d84e306520a3c24882d314e229dc1c340f98546294202eca47149601740ae815f03ae24bc07c83d71ba6379c70486591b0631bc163828b001600b452a8351080a32e4663861d19f60e0c52880b707da17cc2c28e7b1902322452684271c9615b41588d970682155451f8cc319be15f447988071b4618d4258863f126a06d4725815d02be38242c28de707ae374c52a84050562365c6d18635096218fc49a8351197228fc6618a51125e0fb444384e30ada03fc375832d064a33ec2f98e7b1b0629342138421153223ac58984d30afe2b5c4db8a871482362c6f78d9f1c02253c44f8ea50746104c40d8cd11c9e1e0c136891f104a37f46d68a90836b295c3ed89750406295c3ed8783143e18bc39f85df036a0b52101ccd119b205544db8a871482362c6f78d9f1c020cec4a78ddb1bd637f448f8ea5103d03e6525805d0cb2360c63782c70516002c0168a551972331c30e8cfb070602dc6408c89149a392c5278ccf0b3233741a08cf30aaa28fc66188f101f2291a0ebca4703ae295c3ed8e5b016e00b452a835114961014526820308f219646c18c6f058e0a2c0058cb9198e187402e8cfb070629441f685f30b0a39ec6408c89084e392c37588610ada0ac470489171ba6365c49784e312ea0d042aa8ea5147e330c66f857d11e6201c6d1863509620b6419b8783104218a450f82d515f6110a19bcd971b4632e46618d83149a334466c8155136e2a1c5208d8b0c82367c49a833b0c9a376c3a78df111410b667358e6d122a26fc4b941d7948e292c05b802d14aa0d44202865900ba0fb42f982031bce360c67d8c6f058e0a2c65c8cc7190232245268a510682155451f8cc319be15f44798807001618741c184231b2e368c31a84210836161473d8e4b0dd621842b68e09122e0c941968dd3125e138c54c88eb0962080431f893505b21ffc52a8351149a1224210841b084e1e0c24a85870f562b64106800703ae117216cccd11d4a104a101c6591b06292c02e8cfb005a29545268a4f0b3231bc163828b1972331c6678cdd19e6320464480b70682155451f8cc311e2002c30e83831c96291c07ccde719f60fb420285851cf621841588e091ba63a9419b405d8b0a196473d8d8318de0b1c6408c890516002c525802d14aa0d442028cb9198e187452684271c9602dc1f984df1006365c704892f0682155451f8cc319be15f431986030712291c5f2804314a20264271832907c60a3c53d86bb11aa379c16c8a47008629541a88421069e254c02e802f0186031c100820301f22a621c4c389148d180e32c8d8318de0b1c145800b149600b452a8351080a))) (q (q (ReplayFast.packedGroup 6 0xcae6448aa8856b2bcc52541e1948e0ad452c8a4b08b202c4455889d0656293403d8cb9198623c411386c10812078215aca5706ba29620f0ca59149600dc10f82b50b82292463785fb085a32042aa8be5013107560f081d519a2339447642b5884e24f428282b50fb620c24cbcbfb008916f62de8a5491e3073c47885e4913b0a7c67d8a869117291c0218327113a228a37dc35706ba222a2b3c27911b9133e52984cf122e2aea00ec0210046007452a847115550c4643c86fb00fe05ac4998205148e0c442b344e989d22952183ca5512960c1a3e5c655132e292a3d8c7cb0f6227ba595ccdd19e52abe6cb857b155d2ca66498c950d861b245334b27846e1baa592c80304e61fa24bbca59085a09cc33443a186ae109c1d085da878b0f14524488d847a294a338ca490d0a19c44464875895e1174529887512ed2c8e52489330f1217ec07c850310021ffc2a7860b088e08a2522c041035e062a390ca57084e10b42ef87d30d9a29120c0ca490aa61e140c0415382a620ea0c1ca490f0a154c0c14715845a171c2a58720830316cc49981810e2928ee4a6892f0fb61a1c35789ff14752c7e52b862513851a1e43c86868f371e143cd4af794b6122425744978452136c24b4297857a0a5a50ec8b7111516fe7528a1c8b7b16f457b85be91ff240458f88fe8b6316c452448d791ae37e2590c42707ed0406080807d0181254619380430a250ff6201842d07f904764a88a58820b047408247af884e13121e3c27312d50f061ae87ae86730ce41e083c70e3d18c64c18630958b29243c4858f01f1044e088811314ff27fc49788308cfb123c33e8a5a8e8332546498ce519ce298c3a0847288ff1314525412394aa11c453f8ac508fe048c1154ac594aa090456241db83b6295a285ca47040a142c0614b1b800627ea58ccd9f021f2a940878dac8007298c00144e189c2294258bc8030bfd13864b584e0911f398c327888e852f08f414b4b13865220e2588c02112d12c3e05488fc96131ffc2454af382be09e43cf49d1891e27422beca59080615f2001c59911aa293c00181f904552b9e3e988d311892b7e4df866295b3141402a84cc918f152c46788c695af295c50f87db0bbd11162a98a1f088916ce524855312661e142c785b284db293465c826c95ab08a43ea89ee95a31b7c21b4acb949e18a43c185c703d127c652380eb13e12b1e26b8abd800609824dac4170f9e21a44da48498e2610f23d7c40d0f5d137e20784de892f23a439941a5949e125c2a58a1f0c5e06940a8822d0d0a1f4c4d347af84e61eba2c5c43d09310d361a6858a809b10144244027835e0134076803d004e0fe2283ca550476141a2c1c40d0086160a1a5ca5b08e20d2c40f4abb8b9a01fc061433d867a292a426c9cd0fd503ee7248df10c8a280c07d4047906220f406982c5008d043e552810f109a36aa556c91f071b0e346ff4aab94aa0d2c2c54aa791fa241c054832912d1162e52a822b09ea162a53bc40914f5298621583f694432964212835d07ed276e3348a4a888f140c4f48446936f2954202834c92d3291c1f38969045519e613c86788357292c09181ab031d20560e681cf0b5117264938a4a891f123c5108a5685231724122829089cb04dc09887a709ca29223bbc28b058e31ba20cca4b0832276a1a1c34314991c263848a52812f025c52846bd90d21af21c8c8150721026e52b8a4f0276079c04d8776934b20544db460b8c162922450c8a114b1239e4d28a4890db239c52c473392961cca3a6c4250e991cbe3978a5885a30b4452446698cd2296219ec27306790cae2068a5884bf0cac12f471990da1c624c0c98114b5017e02f8a5a92b7279c53047f586ce07343fa44af94b612bc22e45e78bce293a1dfc3bf14a109c61708a76846309c411845c3814a170a2fbc95b14b107a652781e90bed1e9613e87a4954728bc556466b90da19aa130c2611bed2a7e00e8019038d2736011801f038d02ee05980bb0755259e4e68a5280ef291c0758077018d14c64b38a50898b29642628aa107f510d621a8530953b27842b4425784ae135a548c93f14951c5638a822c9343200c4d08354950b200c506496d94961034021832709da09cc04a886111a308dc36041e594ae0ecc54f83ae80c301ac03081e48b1709041c342619bf20c841304515949213f42c585148c93056c5254047808e0a4a1bbca471496010c4b6437386ee048c1b9830b00da19223d0c2370f4116be20688d083ef0f9c0fb871e877f0efc5838344862316bc07985dc805701b4015831082c729640b1836b07e129ee52c840306a20d5253bc07900e90a0e3c289e5050508c6129823094d70fec518ca2f14a128a652b866f04a22592221ca4f0e521b542214a1d9be2191449a864d0cb60224307855d1ce6398c44f894f14072ba470149f38caa294246fc41b08421c7a46bc8d711be299a3dac43508b91cce3da8732939316146ea480994ae202411549c394ae27a44bc444f94aa08ac11f844e818b291c01f80ed018926de1c88a86936b24bc26549ab848a148209cca57045613d409c448b925e122a4d4cdff123d217e5238237047a22b411583e710bd269610885869347218c116497194aa090c4b84445926611124cec40d0032006c501497394a2254c270496d948e02544b6496f8a0a20c24b6c3e70195) (ReplayFast.packedGroup 6 0x51c4c9426d94b209cc268426186ba2bda12bc9e50f1e28b43d54251913e223a109c789145a28644f386be83cb293c244850883c3294c0f0805c81a3140c3c880d083c3091427541df8d82087a0edc76b11e505665268a0f02b1076647b890283ab118c5648460834f29644bb8ac90bed067e33d8436832f106c2108a6483032a442c0417b948a292a0acca4d0dba1be20aac7d913dd052612b826081ab0c9c13888d10dd502f63ed89e912f502b646b8df681331f6c44a407b94ae09441dc81e480e717f406340458c6a18dc5118da2801b00345fc8269115622745248a4718de011452780ad0eba07e456785c917c901160068a4914a2163c385400d98de292c0068bfb04d222ac44e80450366134c20f4045801a2fec13488ab113a291c3d38044806f295c50f89570e2900360398a4d068222ac65c8cc311e2227452887890132291c01b8a57001a31bc52586df14b216a43c68001126617dc640807b0aaa18bc50f855309a61d243b0876d0e4e171c0ec87d310f222f41098721117e28bc262407394b20d04455889d149a32e466188f101322944523800d1496055401b8a57149a29442c78789001a292c36f807311ee02f40a480d480e7295c03980b1150a17ea0aac07b1902056c3c4858f081200ec2068043141a065c41380bc8293287c36c88c081bb140c4f4865101661b3206ac99b0a0627a445f80b3926e1f5c4ff8830816327a430f40738fb624ec039407b949a31bc52588ab0aaa02b43a084d280e71fa4401896a806f01cc526803718de292c1a088ab113a02b43a084d30aaa32040ad8a5880e7291c0398037001a292c3d38a5902be056c52886550f06035426280dd17f6140c367807b11560d0203dccfb150e003403d80b3016209b206ec2691156227402240db8682155206aca4b14a21b7c47b89630682163c5f288ab17f624fc44e4073806e01cc5fd8269115622740cf8a470f4e0112039c0db006e292c52c815b14a200341f683eb154217cc640815f00e631bc36f8a47068222ac2aa889d00f6134c5268741015a24dc28184270a321e2406a87f71042037452940d581aa21ec1eb80af09c6221c52940d58aa624dc213861f0a0611340a286d303a6257c3e787270b962a2c1f080d481bb08dc43040d581aa052206dc0db11560d0206dccfb150e09b444e8037148e1e9c0068a4b0dbe2964211881502b62a845358973132d03462a9893b0bb900de01b834080ab29642068a20806f22ac44e8055006e2fec52387a7008902f636f88f70ba500de4558a51113a31bc02a8c810aaa134c5258a4d0e8202b404c8037001a036c06880bc81b7296406d8a5914960374517840d07e503762c787830dbe199c4cd8a4701ba22b400088e907be1cb44d68b2714a503762e982051336140c4e68c9301ba1fdc4ff87b9081a222c52940dd89160c4445f40db84ee09e403d40d194b209ec13e807a817b2964211803a8133003c00b807a80ab00345258a59084a00ec52c82791156296413b807a806f00dc02a8a5904ee0262058c48903be0eaa04cc07b11560d0202ac427001a292c01dca59081a0fd201bc427001a292c52c827914b210341fa4033900e18e46d184b11511009625688e8801b003452b835d14b1003601b822f004a11645258055001a2fe413488ab113a29445268a5906a2057c52a8439006600ec5238bf904d231bc525801114a6218431d842d1902155404c8be48077103410f4033900611ea008c0cd0059003601b800d014e291a006c037001a2b640588a4b14b2057c3d18a46801b00dc008800d149600ec05e80330d82296205ec03700aa02c4525803b004a31bc4f48503126e2964579840d00a60a5464083411156155444e84d3139a1d842488a128163015401b880304ea17ea02ac05514aa0d4452c405594b231bc5fd826911562274525835d00aa32042aa84d3149a1d0419780ad99a232e467d859c80af05545434055948e29245398037806e09a45fd86df14b20d741b48a570cf61bda01bc8ab00f60da452c40258dbe02c452c835d14ae02f41a08055115622745288cfb150e292c5238037115629640af835114aa0d74401845906ae31bc5268cb9198602b452c8a4b02be08bc0068c6f081a009421381a719021554269874119de336402b8cd0815b1e8c2e08bf9081a087c056818b032e32042aa809917c902f633d807b115609a437b8bfa815b31bc52580ad0825015e52b862f0eda1d8421c871713fe1fbc0bd854315160334446405580aa0d7452c4055816201545fc8269115601ec44e8c6f01b633ec54380dd1492295c0ac80bd01a217ec0f08057057610b452c415994ae29245fc82691156291c0ea8cb9198631bc15a8a4d149605645288a47006e292452b83570dbe17ec2a98a1f03c2251c3a480a90e4a24cc16881810d46076a15accd119b233bc0fc81070b922f920eac6df0ded0376640855501322f9203dc0dd0bc9015652b805514b20d441978a5480ab293c67d8a8719722934058867b19a2036c03d8c6f14960d044558cc319b205542aa8c8100aa22b4523405582b233445278c6f1496330c66c81d502aa0ad42fd81e100aa1e7a23dc1e10bf50ad65fd847b04d222920f0c27d14b1037633d826c81b702c436f81e104d22fec47681e104d22fec5fc80db01ba0ad452c48ed8cf629641ae86f714ad)) (q (ReplayFast.packedGroup 6 0x26244a6898712f603340db88850a1d06de4a686af019a05b44978904802b0054525826d14b5005600a81b70d5e08bc52d8099011e0a2c4c3894d131a04444a58a5111320f84387833108fe089c47b83650e6e294a226c50109aa20443e043e191ee199c36f870d14b6294404781e30ca61404352401594b60a2c0db894b129a294444c88f70222026404781cf148e005439b8a52868b17dc525428b949e06dc35788f710a6294436a8a4c84a700ec1b286c0836f02642c68a5b14b20264047823502de252c4a68a51113223dc1f08345089a0cc42e881b702e205ac088898d130e0d5c387847f0516116c526876f148e292c3c6878b04a6172c12285f706ca294c507852109d622bc10b820311fa20bc355428b86ae296c52c8099022223dc4a5894d14a2226411a816f02e20f84047834506621c3c23f8987131226344c585230f1617440db892f03c623dc47e81d9118a088410b882f0d56080c5298365044e0a2a2c6c551149d080e466847d0405148e52c8a5b011e08d40b78a51113223dc1a2844d08460fd42068a4a88ff07340f2444d866229442d48783149e20540f243e1813205c44a5894d14a2226447b83e1100624bc47e43e194b22944211835711f2292a088c98b1312292408886870d5d04465248111129625342c688f701a62932088ca4901322b944c3898b14b229241f0894d06ae0444139847e822304444ff8522871f24bc52687f7071e126430c844c87c3108c49b897a85bb1be43f8428b82be292a10cc633051639246ea8cd104d215842c087f119b21ccc47983e51b160f3c6cf8def154a19146ed8935140637ac4a7889f07c2247c10c8dfd0a92135c3ae89fa81a7294432989d2813329444c4894d12960b7404c881710d223a44ff86cd14a6293449785010f82252c4a6889901a6261c4c5897b14b20d5c0f58af711ee2404194881104e6011c2068a4a8ff7392432f8e03101a1fea402c8f701550b6616c85c68ff7253c40242dd94b626244c68a4d129625344c38357013221ec434887911d2294c16e822f11c61fea40bc8790131201e497887911f9201644f891f07c112b649784ac8ff71b7c33d87fa8bc7178c52c47fb94a215e652787830af1178e20685e28fdf200c139892f02a51f064f487db10791ec621287928f57336429a405b80b629d23d1ca5514b2296c1a8841508e2090c472893915d60b840af833684d309a45548a3f0b6a0f723cfc633191228fc63783dc8c37158463741db8c36076a31bc6f70df2187430386368f231bdc37c861d0fe218da0b0c63302c11e3e6dd8a408eef36ec582463d9b7618f23a6cdb9160901164a280448e9325146d24743900e01121bcccf106f11cce6788a868e431ddc66347198eee3322005c77700150a2e1458cc68df30a2c66446f78516002a2bfc5c90afd16062e485808ac317246624341868215822afc3410abd09a6134856087571ec411441df83be29620cfc19f14b504861d58a588167048405943fd84e60ff236cca7714b11b3e5178b128d8f27fc56a43918db62b2a1a1c391068517ce2f98a5086770cec52c45bb941616ea35fc14713691ace56f8a568d47075452d468792661a1a348c74d14b10e6643583988bfb1b6438c4275825609d2133c34111560d042af828b199233ec2fe826711e632e43b5461f99f60d042af828b14922fec3d388ab0bfa099c479861f0b9231ba336c8e90e5919863fd88770e65076e30e81da8c6f23cc13341db83b6099a31ac63519f60e0a31acc6f058e0a2c005861d1972331a319c2690abd187e6648cc50e55181e5278ccf0b322caa2b6c23f0ad917f60058cc90c3917d65248bfb0f4e058203dca57069201ea146c28d1b0513263c184c8888f194422345f38ca215d2223c789088d0e8e24f83a28bdf365c6cf84588bcb146c51241df881a077a2eec49314ce277c41d45b98caa1bfc525459d900a2064271458982a61d0a1d1c3a3102d155612188dc8a9b292c52a811f02ae24e4336818e8a77047c0c7450983560f9a0b4c9e902d1134e401890488330d541fd86cb084e0542207c93309c50e36525823d081a20a2130c26114b50c1e2dc8af10b410bee2138423107508666ea865f0719041e52484fd0f1216c2035c15d049601c408f806b024a041c2078803149a283c3ed82a310d224bc340889904e6138c0558913121615c451784271076054c10c805d0502117c20c89dd05f621940f7852d05b9041e5268a0f060e13a4122840d10d224bc44c857100b901ae092811f149a283c151840d1b0632e430d811b00de01c40ae84e704963824434892f0d02226475283f319f623dc58980ab0e6e20845238be50a5a1b743358a4f19a2010c2c183410b6e29245fd83e7020e157c4558205104e31bc493828b19921dac06088a313b2187431988f300fa01ac54388071ba6079c2448e491b06396c73d853a828b051458e415382a620c2256c7f7071d12461ab83f088f7293c36a87850d2111866498c95153e1b1c53e44598cc22a92226ca4d0bde16dc3b78440887f2a945218a230c0d10de52b825312c903e652485890a9a03e2209ca1f13950fb621e843f13d213ec35943eb94b2056c51043e19c92393c3e08a2f10350ee618c831312b10eae1a986fe862322e450e42d184e213c215dc48f095d0ad66088c0f0be909f6054834484eb) (ReplayFast.packedGroup 6 0x382407d835107362c840a24025949e1e1414186d50fb6287c2a980250c0a104c469820906aa200c58b87391456110a1aac3a106a9174602183270486254455b8a248957296452b847d02b6292a0b2ca590546292c523867914a61414255836906d6140c5248271115a059427844ab8ba2295c3ed8a53057612ac213869b12f112ae0ad83f0873712ac1cd83d68cf3293c2e8832e8ccf333c2c08c6e8c8b287c2a888168a8723a42a1444393be110a2fbc869081d174652585d114b117be2c988068ba3056c23e41a980ca06a20f9ca590d3211f2003c1f3000d150e2a182288b972be408945c9887e376a2dbcc89010916d65278a1f0dcd166e72d8a5709ce379c31986f70df218741c18639096218fc49a864d06ea158439588f313aa0f3c6f78e01129e227c7318e730f7615947378e611c9e247c6fe8deb1bb62a946cf8d8b065e0d022c6c72903d106760ce8afa8adb09c43c6434199a20d02035c06b023108ce324823286f318cc16e83790366292a019c2dd0f2223cc01943a18742087a17ec50105f911fe23f89fa890b121452c453790d2295c33584b709661abc254853685a329cc1684379952e0de2111c223137515ae07b83868aaf2a943bb436f8fd60dba1bcccd119b211fc1bc4523848611c403644d594a60c9c03c830886a70f941a9416f9b1605ba25bc4ff07bd0d0654b8340896b2a5c57c44a78636071a242c42d13b505be3a4816e88ff32e42d1447d94b20d742b541cb94b20d440e5416b94aa090c33c816a88e70d5c506435b86b624e2227c409141910be2538e7b0aad0ff61238ac907e90c26529824308e20c221f0ca49011603ac25b43a98b0227ec6c18549109a0dea1c7c35106ba2a3452a438b82be292a1bfc54903f2298c4dc436f800627f21b2c87b09790d4e2cd83ce8683336408942519bde19047008935129e094217dc86909690a7e43d834a853712142408a64852b1f7424c428b84860a6a03dca57084601ea142c2a501c104863eb8152802729442c789d2801f2964009800f02ba0482126ca4b080a06aa124ca59085a1312119c35107f9088647b88fc842f29544a585e083fb1d543a988fc83cf003c33d811883cb36342b141e3838e2a5a0c6cddb1bba15246ea89111b0502460488083031907262c085a30fca2a020dbce6b138a39b20bbc3e302da18f20bac12f18dd05c6640879e82df0f3c3c7816d9446367a074ca49011a01641f380a501d105ae11383531285058e15e856c82b30af411f8294829b295c2ef86b3137904be1a08aa9147e16d406d40998c2e0262094c38b089d044e65c8a4d13661ccc2cc8cd10b450446413842e821f24bc2c440d5891e12242ed4099923e2b1c6fe408595521f1413440618b461f142c04015949a001600a800506ae22845254015813202140b5816f000a005452c898b130e0d5c528806101aa043c5158a2d1496131408887f7088224bc41d411181ae1d9c3fb816b02de24bc2a2838f029a0bea087c0d50fee0264042816d100d035652580151b2e360c67d8113131a29444c3835700c200144b5894917f618cc640879f05ba23cc4ea87910e86296c527848919a20264042817102d608d40888e091cf6296426285e3081a0fcc5238d8319f6294452d87a701aa294c6e984b1005a294c6e98d971d4a296c12280af04660dbc0ac845d1c922f940bb8c6f001a32e46c585811b3e043c3c78ddb1be2191449a87fb0252007c53189fb06f62acc2a441299b2e071c4d883350a91018667d8113013202140b68a5b11ee2f942af8c81191229440b785ab18de036c51f82dd11e61e445258111148e1e9c3b3801502e20be4110832919a2293c11a80051b2e382473d8a591d4a262c4c489871bce28ec287892f0a8a256c5fd84dd0b4e360c375840d00861d0c4ea8293096225d403080d50d82294c11c858514ba2334724863f0ec204a43d385c9053e2a1a094c6f5126a0cd46c583cf0a9217bc6f7816280c30264042817102da0be4194816f0b5608140888a511496291c49785a7008615dc52c840d000a1bac10b895b0ece088452d8113149e12241ab803b10de209c04a841b07520e042cf88a300fa0184529820d040601ac0e4812f0251058e6ee887c82b3294c50785cc822702642a88085802a262c4c38aef0d5d001652c800514a602145278a5b022623dc13081cd039e10220a6ca050925044e4c58015130e200c4a5894d14a222644038aef0d5d021600a80991316261c2a88aef0d5d0206527867b03c500160028a5904ee09e4401894d129624bc0428081100902164c58015130e02641ab819f149e154457786ae810322645284005802a026452d898b130e00142448a4f0aa22bbc3574005930e262c04c801514b209e413b811310f6200c52d89890a1e24bc3f78a1b05ce05dc44188810ff2201448980050dbe19ec3588a4e800b296455c8a5b000a0fac525400586ae11944c48099002a143c0bb8a59130e262c3f7892f0ff2233446481b704ee09e4088808f14b626344a68aef0d5e08d44c88a51044e293c0f28a2d02820cc423e81e70d5a19540a6816b02de296455c827707e21fd4092837f02b2293452385b702ea07f41028a4b0022010c14285770316020423980850d4e093427d8249000a1cf20a6ca59084a058a089c16d0d5e053408941b7925e200c00a80991316))))) (q (q (q (ReplayFast.packedGroup 6 0x6b405488e903161b3c0d8811b15c105ee525800514ae10941ae87c904ee056c20680d90daa126c035892f0086005c5398227115a1e0c04b81ad060e02540bd818b00ca06c40ca886909c60ca4288811b8eb603c414d80ce81b3001452b8a4b02b60152032c04314a60c9c4f883d700f225a442f828f01b20c3a019c7010e0622ea00bca5b1492163c499800514ae0d74525806b02b6103422f88fd10ee201c3668012800b296c00281a71495001652d8a4b02b610340198a53002e00141ae845f00d617bc08d843900ca287c36a87db125e1e0c317885313d2269c1d58153135e1c52032ca7306ba01ac19380430fb624bc5278143091208441e881cd00ca0d8405e849911d208a428d85730c8d046e52d8a4b002e0d7403587db125e1fa4524406b9006228200bc32f087200cc5298dd5149606cc637892f1b2e3a9452d8d830c6a3824527806b0f4e29cc16883d119f6005c0f3851d1972379c08d8e490332056c3ed892f14b628bc1aa83630de60fc20ccc19914961034021815b100620043ff871707ea273c22c4199833224bc05e419991d217fc5878bfb17ca107c4f8826906f226e473d874313aa0f8c2cd8abd043101ae525815b081a1f6c4978a5b149206640358ac90fd2163c021880310021ffc1fa89cf08b101ae52484390066294c52587db125e0d543f48a490b1e1034021815b0fb624bc401880113fe01ac43089510b5e091c23988e90a82153c50582450fa220cc2d689a28333292421c803314a6292c02187db125e28bc51583550fd201ae524858f081a056c3ed892f100627fc2d7824708e6153c41988f510aa21441c14033949610340ad892f14b621a43408033084a0d7421c88990ae100ce1978e5b0d0216144348c6f058e292c0ad81b3125e3a9452d84e71b0618d47048a4f006604bc37c87f100d6374c0cc8a7319f623cc21c84ab1072226473d82350cd6201c20f88030682221c3398e4906e906664348a0f149610340ad87db125e296c524858f04ae19ac58b873f1206221c36d894d0c26242c4898245056a2b242b88677084e129425185e103320e04586886e856b29242c787db125e296c1aa8a7b048e1784293883280d721a45078a4b125e296c0358a490b1e095c3358b170e7e240c32589510db62534309890b1226178433b84a48067293c72d8585149610340ad87db125e3a9452d84e71c1228bc73d8355095229245398cfb00d6374c25b8a5b1496293c2548a4900d6374c67d8c6f17f609a40ad8a2f06aa39ec72d8585141e10343ed892f1b2e3a942738e09006620c45f282b5164112de1b1883117ca0ad4590436386c62a1215ac2b506a2392215acd8318de292c0d98de7056901ae53982d100d60f42254c681125e10e405e83de8067253473d8e5b0b0a21a463782c7149610340ad84e71b06382440188ef14f619a41238e4900ba12a41228de7006512ae4ff86bd0e6d01ae0e6806a870729243c085270446176a1bacde704a10d6e1ad8a5485bb293c66785990f550ad6163812f05ba23cc5fd8a490dee1be430e838304a20d0415a8374892b365c5fd8a4916320ad42c044858486159a004c78713ca002223fc9a51b15002e005861d19721c820dbc6cd0ae9059635d81b7050e059223dcd830ef5119603f882488bf28bc510440b9b56243c16b82811531097e423884515da1ea2105ca2b041505f6205825e8067374c0be8ab10065116624a85aa889f1b543c2867487a309c41938409164e089a1b3c40912a1046611384f1023604620f8c1f107a105b63a6816d0eed094602284430962094209ac3670269110e6cb83e506d9104e6c68d9f08b10fae1c4860887431d9c382427599ce09d46724023804600844dc412b824e04ac558439b826e051c558401b8032006c4dc436d879e0e240b74355804a296a141c47f1b1900962818a4b004a0a0c52381cd039e292452c8a7309e2113a141ca591496056c527847d065d082e48c85ba8413151429485248357010c0d582430bc905967358e6d0d761f8c4e285e88203040452340d58262049c26b402589f6009452c82830d020d542c780d506ae0d7443487db096e12cc309868506da08b431084a90bb220ac4ef8a150d1217dc173820b08610356012828302ca0d541048a4701aa292a105c7350b890356527886915b613fc2c7868114b2283c021840d02b62a141f58b210fbe14dc259866b0fb612dc34286af01aa12a42328a5d04160df4147435594960a0c0128a4714922964539868106aa13c411a82fc86ab05946c1802506aa365c5f2855f0412291c2fa8bfb010a24bc67d828310d216146f38a4909ce141454284e30652296450682771c12056c20683f707d6396c52380431d4a293c73d855f00ba117c1408dd31b562b4c0198e490a3a1b64126823f115a01dc115420984120cba1aaca5904e61212141ca5914ae11f4324420994b211f40ad8a4a828b1584637401186020042012c4fb004903ee3ed87ee804b292c5298a4714b210340ad847d095600942818a4904e229cc2788b210fb60aec34d8978804b05940d98dd514a6291c1338d8317ca157c527859901f629640ad8977081a12ac23d84ff15b61a1401240fb94922fec2fa87a7155232e467d86f90ed6330c33388f30bda27ec3a18d8b02de158c21f84b11bb6291c52c8a7302b611f42068e7b1d4a) (q (ReplayFast.packedGroup 6 0x24d43d18a2f01761262012c01714b21f6c4978499000a29545298a5b08e22924525815b049a10140328a4f0daa005c3c1802480cb01944a840bb9cf62964423884515da0f4c0a48757129e0d4c183808905a215747398a011cb61024348408790061fdc4a84065890a019408f814a80c7197c49a838e802f001452a8a57002e0d2452c401794b6005c499858f14ae292c529800514aa018c01e81af14b210940ad84050322117c413844f149e15c443d871d0695018e525800514a6295c52d8a5508e2005c499858f14b210940ad8405069a01f42b8887b0611005e52b800514aa005c1a48a58803f007c5884053815215c2025c01f00422a9a00bca4914ae292c529800514aa296c2388053086629640ad840502fa1e9400b801915da00f40d7854d05920b2c0d683d705360f1425f86a3115a1e3424e804b076a018c1d9401794a6295c0028a551496292452d805314b21014238834d0f4a005c0ad845f086609fc00e8509136e24bc2f78aa710ee02ec52b8a4902b6101422f843304fe24bc553887b078a21dc0be8323065223fc054889904961e343f380870b86083c10a8941076a0abc15983b308a61bf205dc969015213ca029c00514aa294c52d847114962964202819914b6295c5258a5902b6001452a840508be294c4db8425125e365c00e8c6f17f609a452487a7077a39740d98dd51c9615ec3fb8e7b07ea38245f2841f19f6065430f814511e618e425882830286122401380bb02720ee4029829e83332544242824304ee250c0cc82268507293c66785ed0b320a0c2218aaf1bb616fa1c1c33d0f2e157416883830111014e5248211039a19ec456805307c1051631986f90e5605121c7c94f071d0ff6168808887970b441a343c584f617c21dcc40508be2a9a1d5cccf19b2293c2cc8a490f4e2fec5808cb900c10e861878deb126a0c441d0430994a60c9c184416184d21f140b043a18c9a253c541439d86a62a0a1c7ca071c96295419e87970aba0b441a3838384b60de632b8353077a396a1bac9210aba393c3cb436f9c9e0cf21b1cd970c720e243a142599bfa09621aac39d0c9d0d4e44f864e867b227c73243119be2380a187cdef0c850c1e752865a85fb3a9430842d19d4a183a072c58701c90ad61ab838e82ab055411441b7836e2942145c42707f9080e464820284c71b541d0404d82b6013212fc52314a5095e1a88a5a8167045c059417d893605f2128c30714a109263f08a58848f06542bf423d93e6124210cc12d0d7d079e4f986d6834f0d4c2214195825e1582072c0e507c224f44b7408597f618cc2fa8085198617b46c58d9f149e287c36a8aa502560e6c2e3853e831715ac44b416182c22aa20bdc4b10c81055e20a828a81bf0f2c4e3861706dd015617f881e804f056c1088026804b293c50f85b51091001652c800500aa009406f8a4b034e296a09fca4f0daa163208dc0d30cd9037e33084cd0fee17bc17e4025800a015433084391132296c525815b041628b45178025099a0cec09f80df12661e240ab8517078a153c26d86e902360d5c188817b081d046e525805514b6046c0ab80050cc210e444c802501be24cc28b854f145e1df452984db0f1213bc266813f0492205415d87db0f822c7c21e417b8b3a20742de415781be001402a8025099a046c33084391132296c52581570f4a0da41b584f10ada08d43be8a5281bf001402a8025099a046c33084391132296c5258a490f4a01640ab836906d613c42b688ad046a294c06f8869127a180a0abc00500aa00942668a2f02f504fe1ae81568237001402a86610872226452d8a4b02b6293c1e186e303d61b543c18a1f0d9a08a42a5853f0ffa123411686850f7a1f4c37d83bf0b4228bc37886ed09be0cec274405580aa292c0d38a5a80ab295c2128a4b0366001449787f700aa163c0548a4917f6296c5f287a702c20d7430f8aa91cf6046c0a184890ade112c10880cf0fba1264423825f15da04fc3fb892f14ae0d74212844b0fba126442281491cda15bc5fd86330df233ec1518dd51cba06cc1058e090d3a1a2c4f684411d4a098c21e824f09ea392465c8cc30ed6379c479825118de107c2e5413f906214140f3411b800a0a8c02a858f149629242c987f7027e296c0548a4f0daa025c52b835d14a610940ad847d008610341bb849d0936062c0ca811a80ab00143fb892f00aa17bc09f8a5b0432295c1ae842508960efc3ee869f0d4211da10cc00500aa1fdc2f7813f14d2293a02aca571496056c517805514b5079e1f087b0836322d445b85788353163c054858683330f5c26a417b94b20cf20abca59145e0cf208cccfb0bd9036648885f6804b296c51780248117150c1164081942e1c4a002c00514b1005e02c8a4f0422295c00b8a4f0286101a00bca29149e295c00b8143091210cc0ab81cd0351005e52b866f086e089a002ca5b1496069c0028a5714960d7400b8a73084a02040028a571496056c206845f06ba01ac2f7813f01b1020652781430912033c04082771141020652782110912050c0ad8425010219ec045808d03520464433413f8d9a1a4c34a848a8237294c067823d07721124228830a80cb294c1938277081a010c20488ad00ca01e406440d9800a295c525815b081a117c06c86d5093624bc021835d002e10940bd824b027e29a43c18853012e) (ReplayFast.packedGroup 6 0x152c39385e6835711ac24081d48337287c31787830e2906664f487db146e18941ab82bb1385064e23584830d45064608c8e48831f197c556418d95d20c420c5c68102d105de52782290dc218a40f4402791ee392c73d80271c12281a0b6c40304e608fc15e829880830b0c02041578d8202ea020c04102ad05860118af481f3292416a80f901b9056e011839b1515052e0e38558828b111c39f41439b2e23cc4ea836d079e26cc13a87ea827b104c6ed41399bee37e418b831f032d04a66cb83eb06f5047e1a9865709ce397208cc3bd125503a649089a906422a5432e40e780862492053c7190fe1021e22183cf0bda008c0f14085858627da001cdf71bf20c8418d88db038e000a036ca4917f61e9c123400380060f52012c869004901ae23f8d9e804b287c0124067848e26ca032c8690e11018e143822c80c321dc222405990f60d2a029c56505fa0f2a026c86914ce15a450b825c80670b6439c40258fb624bc463401790d2043a004c31306322992002ca5b002e002433589330b1e21a40028a2f04421ffc40089ff139e17ca002c00514aa29641a889a1149610140ad8009046617ec5108a568013296c01287db125e39ec5fd86331492296400b8869000a29541a88009149631bc0d9815b080a1474134824d19f6382415186f91b06099c1a28a7300860f4465c81ad1ba61dac66188f306c612c40198a2f093612745f2841f0b96362c2218d971b3e1f6c2c28e4b14aa379c31f89350eae253c0138e4f124237ac6ed8aa5092a243c16b87eb137224a4668899f03f6120c4f48a1f0996230c1da8a708067292c28e840502b60d4452489a116420fdc19b883100ba02940468505047e142425c40279c960e0c52a400997f618cc63782690df2181c52581b3004e396c00b8025149e21a43ed892f143e231c2cc8ccf14b2001452a83511cf629243d385851c96099c1a28d971c120a8c65c8d8319860b7466c836313aa0134517841f19f62f940308113010a27ec6c5816d02ee190449a80330ece1dbc02c890b00a62c544a78a010cae0c1c04482d10aba39cc004885a80b3292c52786d514b2001452a8351125e005c434883905f2138c31687451006021c0f4872f0de21bbc0f04033800a29547048e4b002e161452c8351068a099c5fd863318de09a437c86071972330c16e83631b2e0a8c6c189d5149606cc6678cd9009a33ec52786d5145e107c0898d8b02ee21a45f28025010a05b40ad824d004e396c3ed892f143e39ec0198641126a379c265806509ba019c7354033945e292c202815b149e20e4271862d10060a2c2ea819b03260e9c01985f880a7365c0c683c31561013652c800514aa0d4400b83451b2e0a8c6c18bfb0c6631bc13486f90c0e32e466182dd13aa099c1b18e091492292c0ad8a4f0b3239ec3d385851c9629ec1f881190856362c121828117ca05dc6cf8cfb0cce374c6d5878f154a27ec6ed8b150a9219040314027802e009452788690fb624bc50f88c70b32333c52c800514aa0d4473d8bfb0c6629243d385851c960ef421280271c120a8c6c18be504ce0d1420181611b2e014c37c8607149631bc0ad8691009a010c035841f032a32e424d849d035a138c1d582dd00c233ec48b83e51b16011458c89fb02ee05b4320893500b2376c0c68dd313e226c202ccb15129e0d4c183808905a21574739833d1c9e248420585490cbe374c02c849880cb379c265875709ba253c6ed83531bd60c1c49080891c9e0b4419e87970ab9009e51781f2804b00940028a5514b2005c2018a57069210944978a4910d2296c2b7805314961474348802700d6102427a84e3122e01da012ca59000a295452b8349002e0a8c1a28d970806099c6c18e091cf62fec31985851c96333c52d8a4b18de06cc0ad82691972117c37c876b198633ec20f82dd0bda168c1b189d51b162c640bb816d0c8224d43a8802480a724bc52c801710d2115c029405993e206aa012ce4b14aa295c72e83bd0739008652a84150251005e0028a55002e095c52c401794b2292c0ad802514a6001452a85d10176005c396887910ee1b340094017802e292c529800514aa00945248a5902b6101421687a5017609fc01085d114b61474032402180b2008452d4059804a292c52c815b000a2954126801701d22924216821100b21e4c09e85a910d901962388a49042201f447381a900c9019e6ed830f126a37ac188894f1402195c1d083071cda02244df82d1158e0dd2032c0a7115a23fc1eb823b10b9005e00b8a79004a292402c80171496001452a8a5b14b2056c202824d0f4a10b413f80bb00420f9c436806500ce02a40f5808f055e039a033c0191492296c0028a551496294c2e8817d08e223fc194801f014a246c033406594b200940028a551496296c2028a490f4a0084436827b02b609341f38a5308e2016400b822b0a9a2bb4456829d01ce023c0f5402194aa294c2388a4b004201942a683d680cf294c03e8a4b080a056c524805900da0c3411d8067063a0c543c6811f031e2564199821501c102ee51786fe80cb294c52a8241031500960028a5514a6292c04380170bf631bc1638bfb04d21be4524800514aa294c525808714b2005c3ed892f1b2e06cc6ea8e4b14b6009428e82711c1233ec1b38de70af632e420f8cc30ed6172c0ed88f308860f9402283e3061e))) (q (q (ReplayFast.packedGroup 6 0x29441a18005012228c452988e514aa10e452d8af113d21f6c4978313017a23a413883c9100627fc1048a4b0086041443085af0a0a08dc4ba87d10bc6130c15a43c994a2024452d8a53000a0d0c1898271017a28c44728a55087223a449787db13d220c4282825f020a292a12fc7db11ca295452d89e904ee09e4278867b033e19f40cc8588820b010c43082370d82178c2e084f0812329640488a53064e296c12f84d511ca0d0c3ed892f1496100c121856706a20c9c4a88043144a200c13b840907de126433d8104812329441a1800514aa10e404886dd13fe1b7c5298a5b13d20c9c3ed892f062602f447483c914fe126413889cf161e091428280011496010c206801910c22bcc36082cf051d037652880dd00250f46051820107190b3e20484f10266146a048ca530686295452880050872296c19387db125e0c4c05e88e904e2292c021840d078a21841478567100609dc20484f10cf612643608795059e2a9c0488a26878b292c206804314a2001405e843911d20c4c1938245046e15cc1e486c1113217bc2d58803040a0f121e5c67b06c10f2605e86af0d8d0d0e52c8a53068628c452b898100be10241dc8a4a8687296452d8a5714a60d0c1a584d5039a10244a88a4a878b20941e0c827012a0f021a1ce5d0789045e52880130ca2194c2c789370f12140c08b42819b06365c3bd8e4914aa397452b8dd503020dfc0c6894f1402026408f865f05b20a041a143c594a6294449783c50a061e24009858f0ca6194408b43c59b2e360c67d8a51000a320465c872117f605c43b588f313aa076c52487a71c12292c63783c517c9045e14581170dba1f0c30584650ba50f161ee8de71c92365c6ea806703f61dec15e893505fa04f40adca8f02b60e8a17ecde71c9229540c68deb129e026604c8a011cd6047c17e43c180fa228a1dcc861046e09ea1dac0951145060e524858f0305074e28181d28327064c52d411d823a29621acca590802106c1fd43139492163c59142cd80d2228a031c5e900c5095e499850313d21f6c4ff883c83ff32e409440338066171a0fac25714b1068652a8243081a01e41828185927210220a3ce6b1cda068446c83c9114e1d1a096c429083a07fc0fa40df94a6051c09681850736374c58a8a8f01be11ea0b4c015034904864978a5713d2293c1e186e303d618bc56b89ff02d2152c4fa8120840f081c35482cd098d00de52b862f006d0bee378826880ab0bb402a402994aa11c4014855506b10b0e2f5804c83f313ec34240ed951e0e6c0b040df85f6294a01fc0ed007d013e06f8312807f00fc161804e81ab0b441838ac31242035407441f583ea07e453188a702d901960328a52876714143ce414b951e1724011814a87570cfc14e43a1877620221a6c9c1154d03ae07680eb069902065278a8101022ca20d7cc81072a06ba1cecbfb03e707cc637439599020f740c084e503910e3e335877c8713292449b8622870729645258405042a29820c5c43903150d9e1b382d0806f054401b431991d2082424b42fb92220bea187cac3061d0a662ab831905310dfe547831905390dee49080030a910416082851a823b0d4408e425784e6108c12b437593c20432157cd9707ca0aba16bccb919a21c6c6cb8a4f149a015c3bd82d6828723cc0a142d7951e243c16b839b11d6058609e8a8f02c227ea1b3c307061206443b941319ba604f46f58130868b37ac188894f0a7a24841aa8ac305f908ce168836f060d050e2218233028502c63dc80dd016103e63c189e901f10d0e18383fc862f24d44a7831683230644725433d82ea1c62186c30d0e310cde29e831794020d4c18b43338fd61d3a089c4b502250c563ab818d0b0a0c52098cdd302610c8e498895a863f111c1ef40bd925e02f2157cd97053e0abc1c4877a85a70af43e3816f1bee37e419084a706810a760f285c884eb161414e4121824208b2098c275026203a209ecd97027909d66e98a5312420b4c074cd9701d1090613a82410a910266500865705b202241688307061239b43bc80990ee50c76139803a8633008c1cd8b1a85fb0c1c17e83fc862f0c1c17e83ca862b375454743138cbe2822164cde705910c3e18382d085c70d0c1d18d8d05c50c360b886330b6d096e73a825a861339d436242fd9ce60bf2183ce730d890b766c6874885b339ec18342d59cf61832165c3e3061d0b2631e830e857b12c418742af87c618fa14fc63d0c7d0a7631e8640832b0654395429b952e1caa14cc43f0eed066e21f8ddc80cf0a6403341998332295a025c6d50335006600c804a842b085452542698fda09a20b6c16d1161075650f81d4803f006400f426384c6294214cc1750c350a461ca836283b723cc0ed8362851723a414142878d8200ea141c92f13fe23f2029c65700a50a0623085a301bd070e36083c080a739747288e611cea070c029427f805a1b041f8427b94b21034360824884eb365c19a837f025109a614885cc84bb197c06fce6b1cda1de406f425786be00ea126c15b066909064e68ab2846707e44d94215880a0e040c4421188461f2a107c3cf02de008c1cd8a8b068107ee2af812f0df2065439588f302de0f3c0ad89a483e7065466c41e3924227240c741d58daa1c94313879a82af055c52c41b38b7204520d7c9fb0e820cd2033c5cb0e8231bc03341ad949e) (ReplayFast.packedGroup 6 0x30c52487890b1e1e641c48a5b06ba29443c48869018228c402f898108f21024535896b084e01740e98631048a232c47d40c39496103452b8a5b06ba015443480c31462017c4c0840904f629ac07f823900b903fe0618a5714b60d74525840d1462017c4c0840914d6109c5288005190232e4390896b00aa11e4568843b145a28ac43485850f4e010c0148dd319f629547248c6f001a00b41228be502ea1dac47981db088605ec704893501fa2fec3c4850304a21aa43b3820304d223ec29981d281fb365c72e8a571ba6360c06b894f1402195c16c834705a20c1c18484610ee60e8c24f8921027a0972061c0550b0a1e9c5258d971cba295c0148dd31b0629440028c8119f631bc06183bd19721c8470480c117ca2fec0ba8247032a02ac0a181db0ef605ec07e80291ba6360c3d38c6f00aa294452b8a4b01862f940028c8119721c840608bfb032a33ec12381430b0a05d40ed817b1b2e02ac70483bd1cba283c06b894f0a7a193416c808905a20c1c5618de701b903f672589350c9a0b6404482d1060e28044a78b1501432a3c1bf80230141039e3608287042a02da06fcd971b0629440028c8119f606bc12040dd9b06365c3bd8dd3068a056c09840d78ef6374c06f8b15151e0dfc0118ab4818731bc02a87a7149600a46e98cfb17ca0cf40608bfb032a02ac061805517ca0cf47048a551c9231bc2c287a71496365c72e80291ba6099c6c18cfb032a23cc3a1817b126a02ac3bd8de70035030e4798442818321a4528858f0026034c449865107bd02ae6378a51000a32045f280db0f4e33ec65c806681430e6c55a401b8eae253c50080990cae37ac16c8a8f0112006c09582d114fa0c1a041c917107100d648b82f88063193428f8a01060e0b54044842f1cde1dcc12c8de70cb900a652c802914a209cc01a8a4b0ba2010c2d78a55058a10e40508a4900621b7412b40319496010c0508a4914a2030c1938055005209cc43083030f12094410280c10a160c0401a85d1133a296c0558859145a28ac518858f02fa24cc10381cf0062064c23184870105030e0148a4b04e6218402a80350ba20c9c4ce80430b5e02840558a3114a2103432a82a9043d02ae5288a490b1e1e2452a8439141e0914206804301a6174c33a86d10ede06241c68125049e084c49983df0ce2085a050c02904e6292c02185af05820afc02a886106060bdc1808237064e1e9452d827102fa19ec4aa8193093a039c38f80a3041a08040e14035805209cc02a8a5114ae108c52d835d1496218447c80a1060228c440f80130dbe00d4524402994b2294400280ab0626015405580291462239452a868114a210e45078a5b14961034021827101860d5c1b4836b09e21024456822f15e6159c2d782290a0a0914181852d04d6218c41289cf13d224bc3ed80d70fa225d43b240c3805228c452580ab00aa21641808861100621a4497825e8053292c2068a510156010c19380550186296c0558a4b00aa294413880dd081a0c9c52880a9054e007c52a802904860d44238818481bb0374181886110060b9a06ec8250b561b6c36e8736818729243c4858f0026140c06e87990caa1b744398659104e19d458b8101076902ae52c8a571496015452880a11462030c0558a49112221fc2c782f88157292c2068043064e015452880c314921e242c78013126e1e6432a865101561cfc401852d0dba218408886750b3e04041c640a193020282061ca5714b60d742448a4b064e01545288271014200d436f86db0dba207c4ff83050602218420483e907de050409a80cf07ce03f4173403580aa295c52d827101420d742448327006a09dc13c840907d20fbc33d8141026a207c06783e7060a209407e85aa806b296c02a8a5704e2028424e835d091205f4021832710c2160c2d7823706020bdc18186c10d46073433d88ad006a030c0638969040203c419c813b076203fc0cb81f708e903f605480c68143296c1ae8a3900be0c042048860813f294458b84e080ab015452c40919bd628c41a284e7004d015652981f114920154518811680ab29440f88a490122292c1398a53008616bc16280550ba2295421c809f0dba095a04fca5114a602441398a4b008616bc206809f0caa0aa410f409f94a602445258273008616bc52881f114921e2402a8a5b05ea0bfc51582131266163c16285d114aa10e41288207046a095a04ec3cf151e0b240c683168107292c13980430b5e0b0420683270212039c2d980fd0142027c04e84ed030e020c0f64207840a29440028a490f12292c13980430b5e0b144308237048a174452a840d064e1b040ef896d104e109c1278101040e19c425087d30bae22cc37d42ff94a2294c0488273149607c452480430b5e103400986550552087a17ac09104e6294c02185af0552131215ac6d503aa00da0f8ca53012209cc5258861046e010c2d7832714b605f44ce82710f4a1b0433d819303e212740738201071a01f44ae41f1846e296c52587a50cf6064c13884f10d820b0415f817d008609cc41b89550852284417a82ff07a1070e20684ed03e225fa02ac09114ae108c52987a104e60c9c5288a5b09120d740e18a31093a126c5258043081a218447c85af00260afc1608a4904e21e943c6867b06c21a8c02a84ed05ea028a0e1ca5714b6294c04887a11302070c525409194b2)) (q (ReplayFast.packedGroup 6 0x10a402e846908da0df41b882db1c9639ac5f28e0900bd01d602a800714a20014084858f0cd601d4518814480eb00c4528800500aa001c0848a5b1c1200341a882130b1e1e246378a4b0f4a010c201827302c621a42c280291ba6099c6c18c8119f615f41e384790f5e12cc02e83bf047228ac0ab8cb90cf601d42e1872100fe071c0ba80db04d20a6c08988cd1192232c479816f021a1d0c0bd8cd101fd04265f2803114a201540848e09001a00146408bfb061a31bc52587a7080609cc0b185850052374c1338d8319f6065401f88f302de1d0c0bd811100aa00345258007021228c452d803106a2023a088ce4b126a32e4087ccfb14a20014640830d032a23cc0b78de70eae253c0138deb053a0e8c0d78a8b04323342084cbfb0f4e003402a8869006209cc0148dd314a2099c6c18005190233ec1748e5b1c12296c1a8857d1bce28e402e837106fa39ac7258be500bd03fe0068a5b06a2100c02a8585006209cc0148dd31b0633ec2be8a39025a32e42d189fb03ca172458a894f0a7a03fc72581011242379c6f540ff86fa0ac2061c65f12420c3a006c00700aa2954525840d006209cc023800700aa295452d800d159228c45258031011f21a41398a51054e0be404781d1055223e2047ca51087221a4153828305f20efc13581d10662023c1558284801b001c02a803101fe00c4525800700aa294452a8a5b04e6134472d8c6f058e103402184e7000a283c72488690b0a00a46e982671b06320467d87a51c1200341b484f10cf601d42e1807f197209a44678a810656030c0848721058e0cac3b588f302de044c06d410982f624d432682d9068e0b441838a01129e379c3ab400d8062001c02a8a5114aa296c7048a4b0f4e09cc2688e490052374c1338d83000a33ec3d783c717ca32040ba80c318de036c72d8a5b09ce21a42c28de700be2fec3c4893309661f1c49a864d05b20d1c16883071402253c3ab82b5001903fe1398a5514961034524804794a219ac34086cd14a219ac499858f000a10e443489e90fb61a044ff8503063e1f7c023400d814e23cc0b7800d068211743b0876d091e1c42061c74311e60cbc053405f867a31bc2c2819500be31bc19e819511e621a40b7800d134a11743b0876d125e2c2a02fc8f30eae1d0c4a787c7066d00c60038a51000a0c4c6378a4b125e001c3ed805510d2161452880051902017c52d8351006232e43908a3108f22bc40618e4b0f4e27a46cb80291ba6360c67d8de701fe200c13b827909a62c94097883b0cfa19ec0cf8e0917f6107c3b58be50a1e043c22e824700ce039c47981db119a18940a182af01ae37ac4ca85d5126a253c490821b020210c411e876881ff292c49787db10d20d445188479080629ac08e805d071608e42f180ff00ea126403f88ef03c104061b7837905b20d1c1688307061239ac1cb87728063030c3d38a5b00be2944002800713d2365c0148dd300aa099c6c18c8119f6161443487db125e03045fd830d006209dc13c80fb0cf638245f28a4b18de0654479874313aa07ec0bd8cb901ce2c544a78e4b126a379c6f5802713a210ec3af8e5b09760d12018cde714a20014640805501822fec6378a4b061a16140618e4b0f4e365c0148dd304ce360c67d80311c122f940ca88f30e8627543e381fb126a1d5c4a780271bd632e407340319bce31bc5258a51000a320402a8a5b00be0d440608bfb061a05c449780070fb621a42c280c31c961e9c6cb80291ba6360c67d84791472131408e805d02be32e411c83710cfa067c33d8be50ed6076c01f85e31cd61d7c72d88f30f8e1dec22185c31502028406b89b1074637ac1c98549006103fe33d892f0fb621a423c84c50bc619f403a85c30ebe01fc1db81d103c1039e1ee80670ef60282061ca5b00be0d44201800700aa292c0618a3110b20df405540c3949601540038a5b00f6017a055c68114a210e443480bd00ba08a41fd83f7046a09dc360407b80861a0452882a7087221a405e80350452273c11a85ab040a01ec1a8896101ce178a02fca4b015628c402a800714aa1a0452882a70872283c52d89e9005221a405e87db125e08a411a852d04d6082402f880304ee09e407d84990cf613c434281ef08ba130c4ca405f881a2954507805f122e07841fd836903bd02ae02a80070052292c046ca550d022944153843910d202f44978035045214b4135805f00f7200c2f7405f8fb610340218a55141e27a4375829304d209144ba88b3082e189443180151385001e0038a58807f29440028c8110ae29243d38bfb19f632e4033400794ae017c211827314a2296c1ae80ff14ae296c244835d00be108c1398a51000e01ec11883bb08060844174866507ce29ac009849d14961e940ae878d0cf622b404685c30d46248c1d0816d041a00fc19281c5133d001e6f38c6f14a20014640805f04e6295c52d835d0846292c2068a6b11f2004c5fd830d098a126c24e80431c92295470487a70912015443485851cba00a46e982671b0633ec5f280ab032a23cc3a1816f0f8e1d5c49a894f1402195c16c808905a20c1c0a3820d0402030c00381a90382226a07fca491496103447c8a6b0025001e01f8e6b028e226c19c820d000d030e139803505260a9415582a101c2024c536405f80be2962010c99f0041017e525840d14ae00a402a8a51000a) (ReplayFast.packedGroup 6 0x2bc452787830daa24bc2fe86cd0faa2c240a9868d005500465078a5914b60d745288a4f1496010c40186d50112045432a86530ca20fc42138011085606fc2338245091e17f400b86cd03761b1a044c27914a2209403c8305081225540388770810f294400f8a59004228b45158af11462001c7048ab904ee200c72e8a5700de365c6c18cfb000e29440028c8117f60c3430388f313aa099c3a181711baa1e9c5278a4b18de382472e8599199e0f0c65c871b13661dec0b782c900d22f92037c93714a2140c52c8a5b06ba293c1e180d101e6059403786550ca619441f884270f3a1b4c58481670f9e022a037cdd514a629445278a4b008629646cb87830daa16646678d8319f6094404b88250a2205d419e8cb900f222b4303871b03b61b0451a88f31366025472489d50ef61fac04e40699b06365c3bd830d0c0e23cc4ea8dd503f6293c2cc8ccf075202840c7818d129e14f4561865705b20d9c006402180420c9c5298a51003e200c1948029925e21a42714021800e293c00f8a510daa214c4018021133623a42ff4021800e007c010802910060b9c5288a4f0daa214c32880cd1006226401ac92d149e1e0c497803509c627b44f1868f122604fa01aca4f0f061b544978b09036a138c27d868d122600ae01981e88053294c52880210caa001c527859919f6007c52c8be5199e1e9c1ce89b317f6292c0218e091572295c52d835d0052090c23884d50c8e1644015853b081100a652880051496365c6c18cfb19022f9419e860711e627543bd82670e8631bc3d38dd503f60b2465c80a1031a253c29e80db199e0a02010cd831b2e001c527859919f62944002801f14b22f9466787a7073a26cc3bd8bfb19020cf430388f313aa099c3a186d51496010c6378ab904f209dc52b878304a2025c1df80a915c2008452d802914b20d7452580430aee294418183d9082205f4323842b0d821dc41fb882700e2127408181ab0e3d00a66e981fb04ea31bc5258be51b06365c19e860711e627546e981fb109e02a4034889b0ef6382465c80a11cba16146f38344804329445258043015201a44278a5714a60f6420886c106be1dc403788270eb602541c680710c8e00ac52d81ab01ea02fc23788df075d007e52b801f14a2001c527858f0042021c385402194b229440028007149e292c20685030f061b5452987b9004229541a48029146228ac5168a6b0fe61b2c52d842b0d521464128824513fe1d9c41a81d3043a14cc2a385a5086a1482014ca4f0f7229442c786d50be61cfa010ca4f14a61ee42818a5914a21e0c36a8a0f004228c45158a2d0492296c4f9835d04a229ac3b384270d5214644ff883503a6087421585330b4a26aa010c7b914a2163c36a81b710e2224a00fca4914b2295c5288005000e293c3c186d51496103400f808714a600a45188a2b145a092452d89f302ba0d74128809714d61d9c213842b048a008448b832d006a360c6cb8007149e166467d8a51000a29243d38ccf17f6296452b8a4b081a007c0148a31049227cc5f281f313661dec0438dd314a6296c1ae8a6b085600841448dab151e38241338c81061a181c479874313aa31bc0fd827508420d6436a809702ba010c0448cb9072a27ec2a4865f0622253c29e807f1c920e0411c884b047e061c45688a7037a0ffa01aca550472212c45688df10d200d429c85ce80ff294c507858501f9008652b8a5914a2001c5278a4b081a007c0148a5b06ba29ac2108a3106b21b5412489f3012e1e0c128815d008629242bb807f011229544b088ad0a2201a406280ef01e20082044c007149e29440028a4914b2295c525840d003e00a4518824913e6021c5298a5b06ba29ac2158245084e1e0c36a82510ece28b45158a0f0a4200d652787830786075c20b4029949e295c52480871ba6294c52c8a51000a292c206804318de365c6c18cfb19022fec186860711e6275413387430f4e39743c186d50b32333c1df88530cea174c4b1865117ca025441380cd03e607ec01a89b30dd6228c166877b064209d465c8e0901422c544a7853d011232e46378a591b2e16645078215037e39241d48a010cbe047c49087730051022652a8961146622b2014c30904b600a2043ca59149610340218083146209241dc815f014a021c1ae8a5a810f2964525840d14a21b544b5850d012e1042041c32714a2292c02187830daa19d42e989630782257200fc007003d01d6525875b00b61b0200fc01f14a22bc45278a4b14b20864434892f00ea1db454583910106160a03aca4f14ae007c52880051c12360c6cb859919f629243d38ccf17f62f940f989b30ef63204186860711e6275413387430b0a379c14f8af118de292c72e860105321d5c4a7853d00ea25441de8dd306fe0d1203ac5850eae253c5f2833f15e2360c52a8e49013237ac0ff819a803f29440028a4f1496294c19380430a2639246cb8d8319f632045fd830d0c0e23cc4ea859914921e9c6678be503e626cc3bd82670e8605c463783dd0152007c6ea8087059232e40a5818d07262bc47048280800f001c52c405f8e3a29bc33d4055940200c6183802985a200361a38a310111001e003805514a2001403a8a490b1e19ac0068a3102890036528800500aa00c41398869001a01d452d835117f200a46e982671b06320467d82e90afa28e472d8de7083a)))) (q (q (ReplayFast.packedGroup 6 0x73420483b9149500465298d97022e292c0038a5305c2296416f86c11b0633ec528800519022fec0b880a711e62754133874314921e9c72e8a5719a2293c6f38e091baa2f9442b8cb900ce083c16981810ef60dfc0c6802b129e37dc29e82e505fa21841a78408800f296c0108007002229e4524403394b20dac2864011800e293c52880210c5e004452c82731496103402187830daa00d401d8a3115e201e40088a51000e293c525803b146209b45788a5904e6008401a87a50c5e103421c80330caa194c4b5810b03ce087c278842b046a09143df8154806700840088a51000a001c5278a4b0f0629641398035081a010c36a825100661d9c03e407994aa021c1a881b30832022a01dca5114b200441398021006a38245f280791ba600ec52a8351010608444b58e5b197233ec0038a51000a320419e860711e6360c5278599199e05d438d89b302de292c72582670e8631bc06d8a7903d616142a58bfb02f6072449a89fb03ca172458a894f1bce0242041ca59002229440028007149e292c021840d04e601e43c18021006a1b54128826300fb1dbc527862f0f061b54434808903d2022c37886ef02a22a74134403b80f2294400380051496004401080350086294421c8a4f0daa214c3178a5904e6292c3c181eb0dc6287c0f482290d5e0e643ec807d0caa020c564803b084e108c383408394b209cc206826d03ce06e203eca4f14a21b5442984390dc608a43db87830c5e07a439186af01120334507827d04a2025c0d284cf0ede2a7203cca51000e293c5258a59002209cc0108035081a021c1538082806b00440038a4f1496294c2e88a55006a28c4136832e806b29440038021149e1b8c0088a5904e6294c52585d114aa10e443086d510a623a42b98228806729440038a4f00221e0c36a8251012e209403e807912d900c63d38a51000a293c5258a59081a31bc2cc8ccf04ce360c6408cfb01062f94054858f067a0e7465c89f117f6181c29a89b30302071c3a1816f13f60b8c3e385c90689008652d8a590022295c2118e5d04e629440038a4f1496103402187830daa166466782671b0633ec136835d133228c447c815f02ba25cc7048be504fa025c1ed8a4917f60cf45298dd30f4e181c0f988f313661d0c0b7803114a2295c0088005000e293c525826d14621b543c18a5904e6108c1ae88f904fa10344cc815f0086025c0ae83db1ba6360c1338cfb19022f9419e860711e61d0c2cc8ccf12e62fec52487a703e626cc0b78a530b0a05ec7048e5d18de161452c8273081a333c5278d831bce08643ab894f0a7a0084724819102b20d1454583aa8063295472583bd0b0a05ec49a864d05b2003416883071402253c6f3875680572c544a7853d003606441a240218eae253c6678a4f003628040f2811f067e0b6400fc4610061004652c801f14aa100c0088a51000e293c00280f91496010c0108a5b010e00ac5188035012900ae003801f14a200440108a5b14aa29641a889e9006625ac401802a8067001c5288005149e004436a89e90f060544128876f0132200c0194099800e293c52880050f06004436a802114b6292c00f80f9010e09444f4815114aa296402184030c5e022a01ac6510dc627fc01a409594a2293c36a89e90f060544128876f149e18bc3c186d50066200c045402b805600d2045c5b510d207a420b86ef05f500ce4f48a4f0c5e1e0c36a81e9006602265168322810f295452c83511496010c20183270a26090c23881a113f209dc323897102d603d41f380a5018d00865258043003e295452c8a53064e144c13b802114b5007e5288005000e293c008801f0c8a062a00fca53002229440028a59000e007a029c53d15860d5402d401f949e296c21c89e90c5e1e0c36a85b5024202f449786e30fb6287c00a88e9045227fc0a986b90e2900460038a4f14a2021c6cb8d8319f6001c52880051902293c19e860711e62754133874318de036c0ba801f1ba6014c52b801114aa0ef47258a4b1c1239742cc8ccf19721c6c4d9877b02de09d449a864d05b2003416883071402253c2c280ed1629021e52485531589020649a894f00e31934500805b85b200c201ac6530ca2033417380351131007e0298a5714b2004452a834914a2001c527801f1496200c3c186d504860684215882504a21954329865107e2033451885ab006a2262029c011003e2964525827714b60086529832714aa1354238816a802329440038a4f002229242a98ac48023294400f880300422bc400883270652286c529401194b2295c528801f0042296c1ae8a31000e200c04380110caa0fc4213802a802329440028007149e1e0c00f8a590daa09440438a570042296c1ae8af11462292c13b880310d2004406880f30a22029445686c10ee201c41f887b5084e1dd2008c087003e2964528802115e2200c50d890b0b0a365c6c18cfb000e00146408a4f17ca0cf430388f313aa099c3a18a4b00861b5404b8a57146200446e98a0f14b60d745168a2b0f4e31bc70482771cba1e0c2cc8ccf17f60e740fd89b302f61dec044815d0d8222b403b805b010232e43da8129067e035c0508de7035a197432f80e9129e0e7c561853d00a50226528800518de292c6cb8d8319f6320419e860711e627546e981fb14b2295c52d835d00860e0c7248cb9126a01fa015ca2d1456) (q (ReplayFast.packedGroup 6 0xef402d8dd30f8e07ec034405585b2396c02a406b877a013c1a98deb05b22484119800c80b70bac17082f105be05aa027cc6f149632e4073403b9496296417782e105be09fa01ac757129e280408f82d9001a0b441838e6b08c201ac01a402d88c2047c02d401780222944002803b13d2005c28184470166013a00bc0110b0a005c72580771c12360c528826719f600146408bfb02e2029c47987431b2e27540168dd314962f9442b820f19a229243d381f300ae1dec13a893514b2127424d807b162a01bc0138de71bd501ee6c18cfb05ad01de6f380171c96001c5258a551c1200b46e98d8314a2099c67d800519022fec0b880a711e61d0c00885851b2e275463783dd041e05ec49a803b125e29243d3807b15e2001c7048cfb14a200146c18c8117f605c405388f313aa0f741078757129e099c3a1817b126a29243d38a5906a2010c668887b17ca07cc02b877b00fa37ac490836f02020de42be83f105b2200c05a815d001a1f7c36088ad05a201dc017830701922a6a03dce0919f6365c6408171014e23cc4ea83dd041e16143ab894f14b20d444f48cd114a22f940f980570ef601f46f5892106de04041bc857d07e20b6440180b501f6003401482e70d820b4448b802f060e208c1e9401794a200ec00884390d02005c027c0bd07bd005e528800517f605c401d8a4b005a004452c8017146201ec0464017802200ec0038a4f0b0a139c525802d1ba633ec027868114a210e405e82290a5a09ac11a87db141e27a452c840d10f60d7400a80ab048a02bc2e686c104f622cc4018409002e0d3c431404f9cb6013c008803b0d02294421c80bd045214b41358235139e1f6c50789e914b2292c206802d000e21ec1a8807b0156091405783810b9a13ac360886f116623bc10281a3002d013e7248e091972379c027406f8a3e379c6f5403b94ae39740168dd3002233ec2c2803b14aa392c1de8e091bce32e40ba804f8e4233445278d83014e1c6c0ed814300dd00ee5258a51000a004470485851cba00b46e98cd11b2e099c6c18c8119f605d405388f30e86275463780db041e05ec01d819119721c6c02b877b1bce1d5c4a7853d0c9a0b6400682d1060e2b0c490804f1bd500ee52880051902292c01d8011018231bc06d81751c1228b45158585005a374c6688cfb0102015c65c871a8103360c1338cfb02ea029c47987431b2e2754107817b126a33443bd8081151e36b41cd8acd19720582040ce5d162a253c500811f05b2003416883071cd6379c01a404f86fe03b43a085a2807700b46e98d8314a2099c67d800519022fec0b880a711e61d0c00885851b2e27545258c6f07ba083c0bd8e0914921e9c72e8cd1149e2f941ce80570ef601f458a803b129e064429e864d19720b6406f804e80fb2a3c12685c8807700b46e98d8314a2099c67d800519022fec0b880a711e61d0c00885851b2e27545258be510ae083c0bd8e09126a29243d38cd1162a253c01d8cb90301014e4a7892100a501be0bd80698eae0202027c0c3001900ee72e8a571b2e360c500865705b200341688307009e0c2201ace5d14ae1d5c4a78a010cae0b6400682d1060e0c2473687790ee60f34199402d8022001c52c82eb05c20bc416f802d02d6292a016c007125e0b7c170801105de21ec52c8a51006a0a9c525802d081a1b042b384f10ae100d600382df05c200441778a4f14b2295c525840d10c2159c40184090cf605041b08035146201e201aca5114ae122452c835d125e0b7c17982e105de0bac43d80c11212292403c80a90b2e02dc06789688023001c43d8a5914a2294c170832705be2afc4978011149605ac19780351cba18bc21c89e9143e1f6c322801509f21d7c0fc8a7e806b29640088a51000a001c52982e1157e0c9c16f8a4b02d60cbc1ae86c1081a31bc2cc8de71c1237546408cfb006a28c45788a2b145a0fcc03c870b1006333c1e187a700de2fec65c8171061a1dac38d88f303b626cc22182bd00d22f9201ac01114a200140038a5305c22afc52c832705be292c0b58c6f0b32379c7048dd51b2e360c6408cfb022e2f945248bfb02ea0cf43d38195197223cc0ed806d13aa26cc0fd877b057a02840158df71bf20c8418d88e1038e02e41d1803a8023001c5298abf05be0c9c1708a5900fa293c0038a53125e0b7c170887b14b2294400889e90fb600d45188af1149601e4041880304f219ec278819905761622041c043000e1f6c5288005017a0c4c4f48439125e0b7c19382e110f6296437585af0bc60414122897506ae14143638a370fa20824116407d82d6292a03cca5904c209ec13c867a8077360c2e4818d1bd6253c29e864d05b203540064035800e294c00887db14a2001405e83130872293c49782df064e0b8443d8a591496010c20686c1006a1b7c36e89cf050627fc2b980a909322184323856713e20b3a01ac00714a60b8452c8a4b081a365c6c18cfb14a20014640811717f605c405388f313aa099c3a1801106261e9c3ed89e909ce293c4978de71c120c9c6ea8c6f078a0f74430820f05a6200c07d8909093200d45f287951972396c0738149068900d62068043000e1f6c5288005062610e449782df064e0b8443d80a911321c5c4f8857309322184323856708120f2c28d4021844613e2008ca4f000e294c1708a5914ae0d740088a3115ee) (ReplayFast.packedGroup 6 0x292c52c840d14a2004c36a8273004628c4564801b14a61cec0138973117e108c012402794aa006c529801314a21cec002818b000e008c00d8a53002600445258a5914921144564801e804b018452b401f94a200143c18a310daa09cc2068a570846254c13e800710f6010c00f892f0f060ca436780290c5220b441786a4803f160c1498ae107ce0a84049401b800e008c704845b14b22b2424e849b146229546f38011149621ec021801304e62944170832705be218400d829705ca0a1c6ea8df70846295c72d84e7002e007c018402394aa0044525801304da0cba00bca1f149207540c14013802e004452580130ba2294c0118a310181008e0088a4b14a2005c00985d114a619ac52c8273000a09b42be8a57088e0aa44ff81d10051004e00b8a5914961034021801104e6001c528802314622b2443d858f1266004c0ec895306520aa4149402394aa005c52c8a4b081a0044139826d14ae011c003801114962964139804314a60b8416f85af0552077a00dc2ef10c1005e00d8e4b002229645258007149e292400b849b093a2b2422d801f1ba6294c7048d8314a2099c67d800519022fec0b880a711e61d0c3d38cd11bce16143e3893518de0f74011805719721c6a011cc6f0b0a29440028cfb02de1d5c4a780271bd60a745f28cb9035d006e0038a590022293c5258a49002e126c24e8ac908b6007c5298a31011e006c08c801114b2292c0038a4f1492005c24d849d1592116c00f8dd314a638245188d8314a2099c67d800519022fec0b880a711e61d0c3d38cd11cba379c2c287c717ca156c1ce805702de0d1414e8c6f197206ba00dc00714b200445278a4b1492005c24d849d1592116c00f8a3114aa006c529808f14b1006e528800519022fec63783dd1c9229540038a590022293c5258a49002e126c24e8ac908b6007c6e98a531c1228c46c1826719f605c405388f30e861e9c6688e5d1bce16143e38be5126a0e7402b816f0eae006c4a781e5140200b419a401f8f4a1034021827305c20c9c16f886107ae16bc36082ed05ca0afc16080a3026613b200bc007002229645258a4f04e6007c52a833b002e15f200fca59149600440038273149e007c724833b002e15f200fca591496004452487a5000e09cc019826d14ae294427383d714a616146c1826719f600146408bfb02e2029c47987431ba6379c3e38e091cb61e9c66889350c9a0b6400682d1060e28044a7875702de31bc1ee805717ca0e7200bc429083a0d4452487a5081a010c13982b10552005c05786b5041a19ec4f588a6802f103415c82b70562038405780510d8100466cb8d8319f62944002801718de29640118be5146200440608a490f4e320419e8bfb032a23cc4ea82670e8616140038e091496379c10c8025002e00446f38cfb18de008c5f28a310182166400f89b3197201b200fc00700463824008858514a2001400b8a4b18de28c452c80c114921e9c6c18d9719f62f94640833d17f6065447989d508b600d46e981fb0eae253c39d818b1cba099c3a187c70a7a007c0c8864d05b200341688307158632e406e402594aa392c02d8dd30f8e07ec49a8757129e009c6f5803b004a28f44d2877b1972028201dca571cba0ef4038401f8eae253c500801b023e1dec16c801f134900d6528832f141e24bc39d8a4b081a010c36a800705d60bbc179856712ba0f5c0df8861051e025c1b0880314be1b32011c00714b200445288005002e292c01d805b1ba600d40588a5714aa0ef472580228077001c43d801114a2001400b8a59006a02c452b835d0076374c6378c8101b60cf40ba86d5013e28b45158a4b1c1239742c782671b0633ec2c280d102ca379c10c804f00aa1f1c14d88f31972014c10c8a0f0daa365c65c81130ef62a3c6d58dad1582215402682250ece018a029c1131bd6110c188805280c714ac0314023806a2944002858f002e0344008858518de320452c800710f602c452b835d01b60cf40ba86d5013e28b45158a4b1c1239741338cfb1bce086402787c7126a193416c800d05a20c1c500894f0eae015414d88f3043229440028c6f1902036c0ba8a4b1b2e360c67d89d508860f3c0118a8b1972044a02acc93192a28f436186c90585013e6cb83630c7223cc0118a8b053500d6008858514a2005c39d8005190231bc5fd83dd061a05c452487a714b2292c2068783000e365c1338d8319f6379c10c8035031627a40128a551c96016c51e83511ba60a6c70488f317ca1d0c4ea81fb0f8e1d5c49a894f009e296407d8418809f24541a9806b00a900d66f380110b0a29440028c8117f60c3452487a718de292c0038d9714b2099c6c18cfb14ae39747048be5032a23cc3a189d500d2365c6c18cfb14a200146378bfb14921e9c640830d14b2001c43d801114ae0d745f2819511e6275413387431496382472e85850076374c3e381fb0eae253c29e80350232193416c800d05a20c1c5618921009e37aa01ac01114aa39242c28be5000e29440028a4b1c1239746408bfb061a29243d38c6f1b2e29641338d8319f60654479874313aa019c0af815d07ae374c3e381fb126a00d2033cd971b0633ec528800518de2fec52487a719020c340ca88f313aa099c3a18a57000e292c7048a5906ba0f74008887b07e201741778dd30f8e07ec49a8cb900ce01fa034ca551c96))) (q (q (ReplayFast.packedGroup 6 0x2f452580030bde002c52a8351080a00645258a51000e002405e87f70bde002c52a840508e20d4400183bf015224bc3ed8499108e1334282863b003a26dc07580e3003e1b7c02c834b154e0d34039803d07f20bb40bc8384803f33ec52880051902001c004863b17f60c345f2885702e21fdc49787db093220fc52580bd0bde002c00e8a8b053623cc52a840506a211c407583bd136e392c6cb857b0c3e18e400183bf0152210c266850501120a8c6ea8e091bce094429882050ede02b44e0834d019600fc3e38969045601642218935051a0f840ee8cb919a2008200cc0190db623a44098838803329441df80a90fee24bc3ed8499108227a405e808904a214c4102876f0bba270450a801911d218ac35685df033a048c12783ec803327a400c85890246198a00bc7f7125e1f6c24c884113d202f40448a5508720c6447483ed097a1da430c880f1016177450284e88013001c49787f704e2292c52b80091462004e00f82df00f100260018a4b14ae001c3fb8a51077e1654054835d054624bc0be8271002e21ec43b88e9139e092c12882051382010c206832715c2007c20489f1002603bc24e86c1050e0ddc1c6841b11be0024235830a802f294400183bf0b2a001c3fb8a4b14ae02a44978271064e138c40984990fba1f5444c89cf049600ac00b84990fba295c1ae845b081219fc14386c1044e1e742828038802f005c52883bf0152295c1ae817d04e206ac57084090cfe237c143402b94a202a452b892f000e1fdc00b801e801710e424b40038006294c52882a3000d000e52880070546002c52580030f4a00a652a840508e20d44193827304860eb44fc804106b60f5c1b9400d85ba001c2bd87f713d224bc3ed836d05962bf449a84d70eae253c500837905b20034168830707a6100c13982430109000e0018a31001609c452587a509e20092013c00f15fd0096021840d064e09cc2f183fb05521cc200ac7f7125e10f43e0400394a22c0c00a80028047108c139825280431dec18a8a8f129e37ac1a982d9001a0b44183836f06f6078a00aca510872001c33088990fee24bc48085ef089a125a005ca51000e002c1518a528017294400380030efe27a43ed84cd0d2e1fdc49784991082210c005801514aa292c3c482a308e209c41a888470a0a02f4198881309c621ec4748859049623fc05480e500422954202823b0a0e0e1c18587cd01ee0f9c115803d123900865798226802b082c111897880172944002800700061dfc3c589e9099a1a5c3fb892f0fb612644208843002a29546f383bd1c9613ec41f88d50d0632542bd8c810f06002c67d878917f605c405388f30522365c66887a719721c6c4d98e09054637545f2844303020af44fd8935152604f418a8deb129e0d4c16c800d05a20c1c1b781e3025231ba00ac01504161294010401b88460d7413088150989000e528800714ae000c211835d09121e0c3c4892f0fee0a8c5298271003628c452587a5004621ec22d83d7161e026c0a087ad019e0acc4448aa68047295c1ae88e30d8207d200dc92f08460d742448875102a131452540039bce2944003800314a2001c1518a571496294c138801b1462008c16f80788047006c5298a57146209c40038a4b0fee24bc00f4003854629545298dd51c9629440028c810f06002c67d878917f605c405388f30522365c66887a719721c6c5f2885703021ccc0d382bd1c1224d401d894f031a1d5c001813c803f09840e6835d000e010c206832700f21024009401b94a609c4528800714ae292c3fb892f003621ec48d8b0f002e241a00dccb91baa29440028c810f06002c67d878917f605c405388f30522379c6cb800717ca215c52587a719a20e7402b81a7057a38243fb892f1cba31bc0d78a93027a006c003857b1bce294c18a894f0a7a09c43fb892f1cba295c054801f04ee1024360834f05f9007e003857b1bce294c18a894f0a7a0c9c206804302fa09c46ea8a5706ba3974009828700560bf46fb8df902720d2c18d820100e9006e480802b102637e43728498802f0b7c3fb892f06ba204c24c87d51132092c20483d7050e0ecc57940138e6219fc42382948023292427b814f0b61001e52d80111496294400986d500361744529873b004628c400f800700c222fa003ca510026001c0088a4b10f6007c00b87a714b2008c5f2833d1c12006c2e88a530b0a374c206827302c6379c63782671b0633ec5fd819511e61d0c3e38025004e00941978012804f392c49a8e5b19f629440028c6f17ca005c3d38c81067a065447985851bce24bc4c28a8b134a05bc3ab894f01220a7465c83a2804b379c0088a4b003617446e98a530b0a360c528826719f60014009800718de29640118be510f6007c00b87a7067a2fec0ca88f30e861f1c0448e090daa28c4429873b081a09cc0b180430f0608441d380971546098c3b7803f02de1d5c4a78615004a294c3c18a0f087208a43db87d9099e1d6446588c9119a0dd42b440259972043a00fca5100262964011800708a228c40088a4b00361744529840d04e60d4436a8a57084625cc00f8a4880470044525801b0ba2294c52c835114a20014009800710f6010c3c186d504e609b401985b90afa295c1288097084e01743178089002e1d9c3b786ad048a02bc45682030bc6133c0178ae30aee0ca42e7401b8022) (ReplayFast.packedGroup 5 0x27b44f18013121a2104483849911d222dc45a84c880270f0c52787830daa1ca45338177142e1f540d6858a802324bc3fb83c3149e1b542568127026e06b41c88a1709261d8c24c85010faa150a004c92f0fee293c3c186d50d9a1f5424c852f03d21a3c346848a800716542c98af1125e1fdc1e18a4f0daa12b40da81ad0a961c9c50b898f092625f2000ca590006002452880070db60004524858f071d0026008835114a2000c36d8009000229242c7800714a6004c518811a8027005c525401194a2001c000800300221b6c524858f071d004652880030db60004524858f000e0044518811a80230004524893314a629440038a5500061b6c36e86df0b1e00141308a57092e194c083851509fa05cc4f489830029000e0048a51000a000400380130032292452887890b1e292c2028351122224cc434827303b2072c26884c50d96005c3688a57084e01741288011145628b4122876700ca18940014019800e004c52a8a5112220004524858f14960024499886903b209cc2688a5708720e3a009ca51000229242c78a4b0012001c529801306a2005c51880d3133619b200bc6ff02be009a009ca51000e29545298005000200245288a490f12163c52587f7158a153c0098a310036295c4f4800b0fb6194c4eb401394a2163c069899b051500260038a510002292400487f701b100265298001149229440028503126e001c3fb858f0f120c4c52b848906ba002436f8b07095e1adc0fe88770c1500260038a51000a0004524831314ae294c5258ac50a9e24dc3fb8009146209840e78012801329442c780d313360a2a001ca5310d21ebc26286ad00060172000c00114a6001c1518a50800709141018966800324bc5288007000619443298655001209c452587a509e2000452a80bb11d2169c2c984db09c624440144001925e294400180070ca2194c4748271149600243d284f10002198444c85a714620f1a000ca4b0012294400186510ca623a40038a57003628c4336892f14ae108c24482710f4a13c452886510caa001c2d380a90b261d2c44c84db00be00042b6814106c21fd43d680cf154e0d34444817f055a254a004ca510006194432988e9000e1fdc49784e300121f6c40984988013294400180070ca2194c47487f7125e138c004822111321f5440984988013001c3fb8a57125e09c40098a4a8007000c525800914621e9413884f10049000e0048a4b0f4a29440038003077e164c2ca801700160a8c0144017949600243d28a5704e213c40114009800e294400287f7125e00243ed8499003228c45788a2b002e2394409836480332944002800700121fdc49787db0932)) (q (ReplayFast.packedGroup 4 0x29440028007000200440058a5508e2293c525840506a229e452480030f4a1b5450f81ad0c5e1e0c00480a5154609f4007815707ae16a411d825509a210643d7814d070d0026528800700120a8c6ea400994a2000452786d51496025c001800914a20014000801114f229245278a4b0b3233ec5f28c6f17f6333c65c839513f60b1c0b8863719020c3430388f30f4e0e744d980450786001c0058a551c9638240018e5b1bce0032005ca4f0f061b5431781e90e461b8c0f58a1f01120f0c10584390cc2002c13284db0d9a226426c804b0fa609bc45488af00262b9c260401382d200da008ca5914a2292c001801114ae108c1ae86550639004652b800314960044518826c802300045278a510daa1e0c001827d1496025c52b80070546294c004c35d00860f6401140038002001c3fb8a510786293c3c180030022194c328800911d208242f784bd095a28ac516890d13c61a3c09f4011800624bc3fb8a510786293c3c186d504a229a43b3876f145a004456e89e3002e00444f18add125e1fdc1e18a4f0daa004c26c8455035a285c45a83a4802721e449787f7149e1b5400988e9108218a400a4017897a24343948a67142e06b42f384550aa21ff4009401583621262001c92f0fee294452787830daa2bc42c985950012098c128876f0006) (ReplayFast.packedGroup 3 0x296c5268a4714a200140008a4f0f061b5400383c3002218bc0f586e303d2004c52c8a51000e000c1518dd4800729440028001002229e45248a4f0006001c0058a5517ca003c0048e5b18de0b1c67d8bfb02e218dc640830d0c0e23cc2cc87a7199e0e744d980450786392c7048de70019004e5288a53122221a400986510d9a136c3d984e3115e259a009ca5310d224443918a5101121e0c36a82510ede1bbc37880490fda2a740a8400f8002004453c8a490f4e293c5fd8599199e33ec4fd8cb9030100265288005000200440018007001629541a880090caa292c211831c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008808000000090001000000000000000044020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008808000000090001000000000000000044020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008808000000090001000000000000000044020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 90, 156, 172, 175, 207, 215, 219, 234, 242] 0x4040008808000000090001000000000000000044020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
