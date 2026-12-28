import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16625c49883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf25dd256)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1338b6)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1d439853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19623445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc357f23c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12e8ac)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148689288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17e2bc4f88f)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x110e1a432)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x19e27c4788b) (leaf 0x149862))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xeadce252)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb255d2b8)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x102169) (leaf 0x11de34270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbf57723a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5)) (.fork (leaf 0x117195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x108153) (leaf 0x12d82a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x145683286))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdc5b1360)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615266)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe3fa)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11218d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1378be)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844f891) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb6565234)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121e3c272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbd5732e4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf45e1258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10d613266)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x121812)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe65c5388)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394668c5)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x117e2826c)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc4d82302)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfbdf025c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3345686d)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe0dba24c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f897)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x111e1c436)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x123896)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4561234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11fe38270)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc157b2f4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf85e925a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x146685286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b3364)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e440879)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10fe18268)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d439835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122894)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021c437831) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc8589310)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfedf63ea)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19226444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe3dc024e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a844)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbc5712e0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12c8a8)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12581a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10ce12266)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x130830)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc3d802fe)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de33c5788f)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11161b434)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12a824)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11ee36270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b85f)) (.fork (leaf 0xda1942682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc05792f0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf75e725a)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101147) (leaf 0xdcdb2362)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61cc35863)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134838)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff3fc)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394718c5)) (.fork (leaf 0x108a0f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfe5f525e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c678af)) (.fork (leaf 0x19224444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xe35bf24e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x17e2dc578a7)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1722d41c835)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12b826)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11b806)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122e3e272)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11d80a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xf55e3258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3983b) (leaf 0x143856))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10de14266)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcd593242)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1025fd3f8)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c678c7)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11f88e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644b889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12789e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec4f89b)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x1398c2)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846e8d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11e88c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf95eb25a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144858))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x110619430)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd159b244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb155b2b4)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x138840)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434851) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x120890)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xff5f73ec)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x11e23445883) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17a2ec568ab)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x115623444)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xda19426845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf15db256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12c828)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43b869) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10c611266)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc31853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202384688a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc357f2fc)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da394668ad)) (.fork (leaf 0x20220430841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb824c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be33c4f88f)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x11161b268)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd259d338)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181f5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xeb5cf252)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x107169) (leaf 0x11e635270)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12d8aa)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdcdb224a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee1cc33863)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615428)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3a473867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xced96242)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff260)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2444788b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11a62d26e)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xde19c2782f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc758723e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12f82e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c48821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeedd63aa)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12263d272)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbdd742e6)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf4de2258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10d613424)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121892)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3946a8c5)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11f80e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x13225c4a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12781e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee35c5b897)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1942a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd45a1246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x139842)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xe21bc35867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11e80c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf8dea25a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f44087d)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x110619268)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe95cb252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea39471865)) (.fork (leaf 0x1021c436869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x120810)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xff5f725e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe3dc037e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x142854))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xba15426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x112a23)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf0dda256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13a8c4)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbcd722e2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf3de0258)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ce12422)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcbd9031e)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe65c5250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba354668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc4581300)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da3945686d)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe05b9370)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3545a895)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x111e1c268)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0x123816)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12a8a4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a804)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11f637270)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc0d7a2f2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf7de825a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104147) (leaf 0xdd5b324a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c440871)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1348b8)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122814)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x129822)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11b62f26e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da39471865)) (.fork (leaf 0x1021c437851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c6786f)) (.fork (leaf 0x15226444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe35bf37c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c578a7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c629c51883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12b8a6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12363f272)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d88a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023fc60881)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c868))) (.fork (.fork (leaf 0x101153) (leaf 0xf5de4258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdc5b124a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14426)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcdd94242)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13783e)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe25bd24e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f636c5d89b)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd55a3246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee5d5254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb5d64234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12163b272)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846c8d1)) (.fork (leaf 0xe21bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc2d7e23c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e82c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x110e1a268)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea5cd252)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb1d5c2b6)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1388c0)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da39462865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xffdf825e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4688b1)) (.fork (leaf 0x13623445883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2ec578ab)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x133836)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf1ddc256)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643274)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190623c84468c7f11f448f463d920a18d2318c7d10c6118d640187fd126918ce24f87b10c631f5425f462f855a12e230ec91f08f2185e03e81e080eb142c03a89208b6318044db85fa86ff0dbc492836306fe248c46e85b08c2b247c494844700ae0782301c0dd01be12f22f7c9750ca917ae46f88d1089d16c637c887f108916be48f81eb12c6079a24fc9210f5a127c3d845ad92320d1c03380b280eb24641a38075016516ae1858309097116a617682f30979169e6c08d9089ff13fc5fb45a589fe2fd22d1c4ff17e5168627f8bf08b3f13fc5f740c981922c3a2cec0c91619166e0648b0a8b2f0324584459581922c1a27bc4f71601164627b8afe8afb13dc57e457789ee2bea2bac4f715f113e627c8ae28ae313e4570456f89f22b7a2a9c4f915b914fe27c8ada8a7b147c540453b8a3e29fa29cc51f14f914de28f8a7a8a6b140452f45118a22293a299c5111499145628a8a408a4b145451f44fd9462149427e8a228a63149450f44cf9226133a149c91505250a4648a8290850b2444142428385061bf4491452f924a23ac388886c8a5b0aa41fd452b8c0226942ff442f884610bc49285298b2617fa291c6050b0a175a28cc56f0ae224d2287c4c30a12140a286c0d5123513fe5f5800117d913ee033805e809b0b4c02682da89f32b5c26b8ad889ef2bd457b811f8b42247c08f892489eb2b944ae8ae681932c0c2758b0481832aac0608aac8017002c55e8aab155a13d4005851d0a3e2af40648a7115022a4c0058abf15362a9227aca8512ae2a1a064caad1556299c4a98a68801714a4064851f1506147453a851914ca144452a84f909ee13ec27f850d09ea002c6c78d8d13c9002e00589f289eb13d4500450d8a1a282a27fc4ff143113ee27d8a2889ef13dc51c44f98a1e291a064c51f0a3a14042888515152e2a645428a87150229c45398a6714d229845278a41019213f427c8a211446287450882c9141d03265188a2b145a0324291452995362aa2292c525141a1304507452589f22842291c5531235147e53b84e914f11476280851914c5140628e851f0a0213f427c8a33146a28b45108a23143a28441608a0e8a3f1454521451d8a22294228cc5190a2a143c52245198a22294a28aca3b000628f2288ca490986292a287c4f70a0228da27bc4fb09ee289a27dc4ff09f6285a27fc50d09fe2822286c50d0a1e36346c589e28a1f002c4f8450d89ea27fa280c4f709fa289227bc4fb09ee285227dc4ff09f6281a27fc4ff0a02362c6c489e08a03002c4f744ff89ea27f227ec4f709f2284a27bc4fb09ee281227dc4fb09fa36246c389de89fb002c4f644fb89ea27ea27cc4f7140613e427d8d851b06276a27dc00b13d113e627a89f689ef13dc27c8d871b0a277227cc00b13d513de4fc84f5922a27d2005c91113cd0026004899d001513ce004899b001513c60048999001513be0048997001513b6004898d0015001e0048979001500160028945000d13ae0028943000d13a60028941000d000e002893f000d0006000893d0005135e000893b0005130e0008939000513060008937000512fe48b8913126112f648a8911125d12ee4898917125912e64888915125512de486800a896b23f400544b3917e002a258c8bd001512be411800a895b207c00544ab903a002a254c729000d129e3938006894b1c9400344a38e46001a24fc721000d127638f800689131c6c00344878e32001a242c717000d120e2d78006890316b4003447b8b56001a21ec5a5000d10ee2d18006887315dc00144378aea000a21ac53d000d0fb629d800687c714dc00343df8a6a001a1d7c533000d0ea62988006874714b400343a18a56001a1c4c50100050d8627f800286bf13f4001435789f6001a1aac4f9000d0d4e27b8006868313d4003433d89e6001a19dc4ef000d0ce62758006865713a400343118986000a165c4c100050b2625f8002858312f400142b7800e12ec00242b5800e12e400242a5800e12dc00242a3800e12d400242a1800e12cc002429f800e12c4002429d800612bc000429b800612b40004299800612ac000427d800612a4000426f8006129c000426d80061294000426b893e0022134c49d0011099e244800884cb121c00442618906002212fc4810011097621e800884b710ec004424188720022113c437001108761ab8008842b0d54004420b86a600220f6c2a50009077e151800483bb0a8400241db853e00120dac29d000906ce14d800483630a6400241af84de00020c1c26d000105e6134800082bb099c000414b84ca0002097c261001104b612f800882570974004412984b60022093c12f000904960968004824704ac00241218252001207cc127000903de09280048187048c002408f82420012046c0f70001022e047800481130234002408781160012042c0890009020e04380048103020c002405d8102001202dc05d0001016602d800080af0164000405580ae0002028c0550001013e0288004809b0134002404b80960012024c049000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf1e1e383cd126514562b7853915962b345618ac115362464072891b15562ac454f851511e72a142a58a868a7314e455588f312322a6c54f8515150a0264543490f8322243612582248e4732743918c9e82c3058448e490b85620acc25c48ff8c5618c247ec92712120fe232fcb450c1a2d1a027c3670971012602780490cbd14a6302852891f316c44118609097d230e4618a2e8a7314e455a446988d2356247ac4691aad23ce29c8ab6916722cc52d48a5914a29aa477c039009e0b52476c1d112be0752474cc5b05ea3172473c927080e109c1ad83f891c732743eb8c9e91c30b4c0da82d48c031b5c26c860091bf186c0c784bf11a7001425e48d197a21b6c5e748cf974a2e245c048c998b61e1c62e48b7923202cc4aa80b0884f22dc21389248d1b04741db464185b6252416b4551924e0dcc29dc42507e30fe44c283f08a6b248c13f846b071d147e3e987cf1269147632089288a03246405d8949016d13e6491827f08c20e3a27bc91f03de07a20d6c42d026a0ff20d5c1ad035612e227ac68d12511316051874c87672474051823702c1043e19f87d7124104364918363080a0e3a064c3b3124902fe26084c481470434087891c801713d446480c909ee144457984f90a7614d400585010a3a147c5698ac115aa2a1454d80bf150a2b0452b80a3123102fe52f8a73119e2a1c5428ac31582299c53480bf0aa2246a467ca8114de29fc54a8aa501822ae229ac535151e2a6c551453b953614ec5528abb00162b52464c141163913d65988b2f11922c7c27a8b209193144457785910b3a15c60a08b1a8a2315c446485391576144429d8aa691932b4429c8ab515562ab45678ac312b22b0229cc51115362a8a28ac4fd1515144627e8535152113f629c88c9119e144428a88c309f9233e4598a5c9193229453648c39456139c51648bf97ba001c5ef48bd982e001460c4815984a1cec613446d999620546644419883211b44918d2b114e34b220cc91d1a561064696446d9a561024696446988da35542348d5288db248c2368d5508ca354a236c46d125122ee6b884f31ae514f66bc80091af514ee29a8a950a7a229428e8a708a6b14ec45d88b30a6922ee4528a6e9167295c48c807314b105065888141162216fc5894141923a2c4c0a08926915b30243898c0a9153078448f48a594ce01fc534487398aa319c6348c5b18ba313c4c48c4690a312fc421c4e90979202e2c985fc9013202c40489348f1f1e243c743d79a1e0f5c688478f8f1e12fa41cc923094e12744224833823e01fc0f043cb9a1e0f2c68848318bf6208c1ab84be905f248c42389cb10910fb648d83a907da1572411c5f7087a17ea410c30705fa12f240fc4190099207648f81150ed907ae0f5891e8a5b249c211852c88cb1194408c4691245113622689288ff3246c2a487f38dae156a3f8c91d027a103c0b145d38ba62472234c8cf08d224a23f7c193032a12e23f6c401081624ca3f5c933048a07bc0f347e98e221f2a3f0c927081e04e41f947d9929e074a3e1c1f1020a07523dac03b12391eb608d81e08f57065402f47a587820f0c25e409d8136027425c479f86fa0dec25c479d88061034499479b92421ec44e587b28f33246c2af83a30ab51e2e2d482d48f071eb4490477f9086248a330c7cb0cc21f023b6c1f103d11d860f081e701861d7e0f984bc8ebb01c4059475b9a1e220c68847598fda1fc425f4757935e1fea3a6c1cf1296074a204c409124d1ca649383f9130e0fca102cb95040a2e5a393cc7b0f4e31f2316c6290c4a24d2313c6270c5a24d2392c733097511b66a98d5508da234c49047238fce1f8425f472196962d8238fcb9503ee2e5a2dac5b50ca11c763e589a90f89035e06b891a8e3716dc35d47199252160434789228e2f249c1b784230dc51c563da89208e07148432646fd86c6163232ec711116a1972374c92706de109437146e790e2273c43a442f885a10ba371c3f1124d1b8669f84ef1a811b7e2c984be81b3246c12580d88cc30ea433046d58e5e1fea369cd0f1a22222c44684be8d97246c12980d88d93036448d46c3897e1bd43da469f9026193206ac91b12a20352336c9c51191149e336892680ff01fc293891a8d3b31dc644469999aa13b466b46939abe1a4a34bc98b089d1a561b184488ce319c46b446938ce2359a348c87d10f624d2347c35d0cfd1a362288971088d1a2e43989248d1315844d0856288f724742e9847b0ba11a1e2c384be8d0b119c0cb844c8d071c143e446818c6e15e233fc92908f2163233ec5b70d9a181c2ff467b8ba619e6303860b126919de68783c51a2111b66a9846d1aa919d63bd89a50ef119ce3f189348ce3358c2788d648cdf203c3e4466d914622a4491836307e519ae2fb89bb0bf119a63c0878312690a4614887151249199e48e85d11376173a332c70b0ee1198e1c9897f0729163649481970b19198625484be83fb2e540fe8b968cbf047421281808cbb1dcc4e987708c6718cc490458d88c6113a087c10f0b1a248a03fc07f123d14be1b183690a5e24a2225c44b12510aae15582a70971196e491838f072e048c1e084bc8c5f0abc3174659884a109c2fb4657823a0ec2329c91f022607aa328c5990bed193e38787c08c9b1f244e887c68c9706a448f46498eea273c3bc46478f0a1dfc25f464586de) (ReplayFast.packedGroup 6 0x1a163428928938b1b944e1c1a91383069c25c49bb923208dc03280b29373045c48849b586f20ddc25c4965923a1054085815f12ca05824d5c071065d267613f841505a5266e124822f026608924ccc91d046e03fc0b049978062052442449938a82157a1a4c805069224824c7c80510022464207803b05a9263649088010f0525c6202892706b614b2495c9190176253405a491599e2340a2d1cce51982168a480cca1196123ee63f8c9291bf31fc64748d198be31c2461cc37189522fe61b8c50915b22fc45648c197362eba45ecb9b17691c063808b8491772dbc5c248b396de2e2a2cac59516c105060a08b3c914b2c9459e481582822cda2cfcb25166d15f629b88d118c114de29b88bd189914de40a85370afa167c6004815902a30e229bc8770a6e24045e3487790a2230c5d848518fd623045ce47eb8e0222ec5c347018e0222cc5b847018b2a22945b146e192e2117c48f84590fd516562ba8595169915d60a08575167113ee26180130b5613ea0a0c53f02822c9a016c00f001a130402282ab00591a06183878d0f2e0bf442845318c26062c46f44998b8220ac26b85990b061a0224bc8fb0e010a5e24c829687c3125c1f04287892e0a1a27ec4fd156214c443b8ac88a7f13f429f86e1156511a648a8468883310644954987922a24aa4bfcd0d1a3925e66858d1c92ef343468d49759a16346a4aecceb19f925666758cfa92af32e434c4953993632b24a7cc991959252664d8caa928b3264655494398ee322a4a0cc79191124fe62b8c6a927b3164635493b98b231b249cc5a1188513fe5dd84fe926f2ef427f493197222e9a497cb93175116765b48b7a8017002c5ac459180162d5a27ec59109fa2a322c8ca89154114f66b5853c8ae335ac6b745118a222d02299c511167d002e288800b168514562998b288a2324bc2b8859d0b2214542888af0925f14cc596492d8a662caa29ecd6d0a7919c66b0867088d33544234492b9a9e11a247acd4d11e9245e6a588f4883334a420c49159a4e1062416cd251059202e691882c8fb334844054699998e1f622d2ccc50b4911b6661869908da333a34cc69919b5234662488bd902a30d22d0cc070b41166e602859a8b2f300c2cb48ad97fe15f240ac59f102a22f45fe88ad181922f645e8c1a902b205461444ff979a13fa2bbcbcb0aed154e5e48552917f2f1429b459f9202167c45f8bc311a22f4a45fc8bf17c124065d688c3973223065c188bb96da22ce5af88a59692165659a857582822c8a29fcac70a61050643b81410b2a15d45748ac50a7d05060a08b1490ef2abc370ca891539149650e85248b4f286c292453d8b4e14f445d8d768a7b14f46bf45a78b4e1b8445d8d748dc314f46be44198dc234f420c8d328dc31b846a3482d905a34ec20c8d30905b1b846a2480b901634e420c8d2e90171b846a147d98fb211b466947d98d32337a2d2c5a508da33422d2c69919b9168e2d1846d1999168e34c8cd88b4316842d188ad1829168e45e8c228b432054618459b8b3616844568c128b4322f4610459b902a30ba2cbc5970b3622b4608459b917a307a2cbc815185915f62be8597115a303a2cbc8bd183915f640a8c2a89ff13fc2be88d117b515f645f8be88aef16942bb88d117b115de45f8be68aa7168c2a988d117ad154e45f8be48a6f168429b88d117a914de45f8be28a6714cc2cd851515da15f2299c141163114c629885970aee154c575453182822c5a292c537114a22cc29985250a62230a1bac03d12310da61ba892506d220b449147c39a6a109c69b47ab997e32f43d58cbd069232fa3d5c805124111f623c847d0fd224923b0c761123d1bae261807d0f5503ee26b8145022e03ea283c0010e6e1c3437545038986141c281476d8c0a202a02fc4c300ca017a325c4c3012601f402f464583e204143ec87c28227247c089876c8a5f0d6c29745238a4624720f0c91f07560eb40f0444791d624a447b864b088d143e322892887e30fc449341658a9a18e42874163923a058c4ad816481ab035406b46638cc6248a048c4e90121113e22789288dcb111c494445188a224a21d8c3b11249001e00386e48bb3176448e432f865e248243ac0010dd513be27788c0908b2114491486f90de2492438c877124921b6438892489e313c4480472b800a1caa412c86d124913ce43a8924893713cc24d40b7816e24623d9c7b312411ebe3d7892084e3000413847b18f622482276c4ed10490e3e1c789229223135c07d432d865a2482198c33112410cce1998920866b0cd4490435989da0d622d9c4eb0b65212e261805e816302c448c40bb81762462059c0b3123102d605a8918817302e448c4849898200b21cbc39712450e4e1c9892287230e444914395872a248a1dcc3b912490ede1db8924876b0ed4492443f89de10fa423c1631239014e001805282bf057c48e43f987f2249a1f9c3f3124d0fde1fb892687eb0fd4493457989ae15e20f2c1e5123d079e0f3891e83c7078c48f4263800e098a0f4c1e9123d0fee1fd89269083211c49145d79092248a2eac5d51239173e2e7891c8ba3175c48e456f8ba224722b2c84b1245158e420892281a7034c48d40d181a2246a224c449125115862b0891a8abf130c281455d8aca246a2adc55b123514e62b1891a8943157448d43cd8abe246a004c0090941))) (q (ReplayFast.packedGroup 6 0xd1c54747e9901e1fa255cc03709791b162db85d08a971b043628846813302642a5891a942b311c6318c65119230cc46145438a86285252fc0b3010602d2368c6d114bd063e5a28b470316063c25e4a8f84fe10141694a7582c203e44234121839a04840e84a5b84f20b6a52cc4e5079928ae07080e3126507b60f684bc939f247420289230b16229c2b74985914e0aa41fa46959252118434a45359246101429a4957925226141be89570f3d26164948467089e11440d085aa92af16ac4e7453f89fa14fc5358aaa85b30b444c282d8902b119c19747c389d612fa2d3c7c30b4e296a3e1c9230b4e34244bf8a8f145516563e18b331232296454d88150e4229c42ca49398b4e28aa234c5a708d11eae3d589568b4729d43d585a28fb3169c3ec446d8f5611b2496c7c3125922b651a88ac8b2f28d42cb459b946a166a299ca35127114963e185328a2b1f0c28a41418a4a1f0c0a045118f86144229bc7c3146a149429b47018f86149438047eb8f8614943f5457d8a4a1f0c51a857d18e12ade29287c3102921de3e1852510ed214629287c310a22eba55ac7c30a4a16522bac7c30a4a15d229fc7c30a4a14fa27ec7c30a4a13f22cec00b0b39261e2d389868833169c20c482d8b4e20b2405c5a71015257653a895c92b329d44ac45a58f56169234cc7ab19761a62559ca7519cd2ac653a8ce8955f046c4884aa9823a07a2553c14d029e12e24b5c3f712d60fea352c71f17451a8635286a1097d2a9648e822f027a05824a3c0b9128e02da4e3c7af138e1ec2551c91d0bb226c42e94965923a00ec11b89649543316c3408c5c953f249c21681490dc52a7601889ea9533139445a8770952f1b6c48f81970b5d2a56179803705b11b9e4ef88270dcd2a4e07480e70fd92a4641389df0bad2a3e68b8d190eb634046824a8d9a1e22646884a8b8a4a1f0c2ba865f0e412a26207813d15070fcc4c883f495030d243fd4a7f85de0bc44994a7d923202d44a580b889a7134c26380be94f7249c207813507ed059e08581668ebb246401d83470eb9059e01d841502cd1cc649286e70e221a4445888248e5b1cb439884ba94f3220c1ea892494e701c448c45918de21dfa005c7c30b2229e45998a7714e6002a53cc533001529de0c28b1e94eb249c670836919c51f0e57280a315cd169e3e189268a4b14941ba85a694e7145428849f1827a108c1fe45478a8e137c4f84a718cbe2c82537c423076100be48e802f080e29b608581609133226c44c84be94d72b0c0728ac094d3150c2a384ba94cf0114017884885930b24160855a8ac3158419c855a893b129424e87ae90f310941fe48398e2221e2333c91d1146162c33344098812248a2b5c92309b6138425f84bb0b0620e2138c28d04e100ce01988488ad318142c985f887db15ac2b48934875f0ebc1f64a65924e04f420383f294c7247430285850a46267c2ec4a618c0a12fa382c7c10e0a1f2c1d484be94bf181c2fd4a5d80fe22a252dcd0912fe28ac68b8d190cee33fc68243af875e0e8425044fd953613f252cc5a7007a149252bcc3b189d188e5a28623168d2956687889b1a21012e05b804b016506165a28185168d294e318871d0c9a1c2428d84be9303164c27984830bfd032649280c913020eda528c7d50a361f1a527ccf31a0929365a2861b168d1d6664e8759193d10d61d483a10f610f7e21a83df0f61292e07684bc87c71c541f18782833b0a3c3e0419b8336067425c4a4980f602421dfcb450c262d1a1dec3bf0779291e3e583a90f8129161188229126515ee2bd85789487139448d43ed87da1ec2520cac3158203ac07884bc947f15e425d4a3d8b7e247251dcc95194d28e6030884a946f0a8c14f833b106128d65fc828117f528ce21183fa851f0a3c13847058e0a1f2c252877a946315bc19e85d0945f33dc516cd071a2d043e08784bc9457261c4058671122e15c4349853c877b0ef44994a2996e62e224b4c969124d289e284855e944b139432e4a23875211f448f4a218a161eda50fc631097e1c143e544c9899202fa2aec55d13520f32361c9210c6618c428586c2943b249c09e8a1b924e101c3944a199252067c50bc467089120464088926942b14842af4a13924e051c3714a1189b217ec1a983cc9023051c21686e288df11bc4084a0f9246103c48e858b114e175a506c6c10e350a0e21383f485030a0c14089208de7109c21687708a0f1bcc2834a0b881e00ec169496183ca25840f34a098976280405f4a07884e108c3b84a058df2158a079c0f501e624ca232c8cb125211940cb844c94072474207810b140604fc0b04a03923a103c085827713fa0582500c5c30b8212ea4ffc5c507e527f609c84b893f7248c49a8691113a210236ec6cf0dba1a424fcc799079a0d544ef46e78dce24924fbc249044927d63b88775090e20c24f9c5bd0b7612ea4f8c4cb017d27be36d807f0ab527b607f8131122127ae16a897d05b1207e490850911ba27aa026c04d103e229c48e49eb92421bec4c649e9897e191c383877a93cf175c251877e93cb20a441584ba93c7051c09a891d0d8216fc35d49dd905227724f0c4b90fde03ea4efc87f110212fa4eec6f10a0d25a61f9896907f5013e1b2804e8ebb246411b875c93b7090c12a893293a709d413849cf9252119c0d1844c939324842338069065d) (q (ReplayFast.packedGroup 6 0x25fc679893919de1d6c68b4b99902e27d222ec45d09352e4e493836f07ed0eee08e83ba928308ac3ed420598763154439893b18ea25046428945192a2bfc6538975161a081449c4b91923a00ec5524b8b924604241e1839484bf098412f8394970f0f4c53c84bc86d30da449349c188a2113c02d89c0960b13745824b858c7e11e44374b838b26183c2ff4b7b882210144174b71924e103c09e83f28c572d143158b4696df139436b882296db316c3cb8c5c96c71c7c5cf4b37924e16dc59b89fe898f29e42634af194622bc42e843a18faa0e843e44b6188be126a5afc73909c61dc2412c925104a275c4374b5990021cbc3ab4b5789ba1e5c3b9439f99fe0e7c68043c59a1e344444683c496ab249c51989670e2d267e2ec899f0ba12d4e4008b34969b294450f46c78d7e1b1c49a4b4b89ba18242fd4b498ea620c2569c3491002282a263c3d315a503de48e8609098e2a8a061c91f0496079c06188a8815f2494537842301ee0ee2056c0ad015e0b4a5a1c51f09d92d060918396967f14842ad4aef80d62bba59ec70910e12ce6493840f027a1ca2537ca6f12492cde207891c95e701ec579498d924a04744c64b35901e1b52598c1f503de24ca281c5170a052cbe48f81f1022a2542596c6050b652cae48c822d1232037457a4add869a2b72219c9250866195a594c1f300d62c0251acbc104762efa288ca350a2225bc59d45118a222d4a4b7cb45168e25bc59943c59a1e0f146884b279246162c37d8b258ac6275c3bf456d8ada15cc25f4a6794ce1b8a1b9c19306e62aba591c40504ee0b4a32bc92508f2195a3c9c8af0f261dca264c7350991285e49485ab142d28ce1b78a32938f04fc4e346fd92320d1c01d88b68a832b341bb40898dfa24a2041c5410a8a12ea02ec083011201740484b1d9642229448e8b4f16a20614599859e93ef248440287b08fb706444fb46738fb619ca092c91d0c0a161c2e8408583a6021409285a8960f01c40e64ab18c6212fc38487ca925f24bc5c68b80940b08b40cf8224896b1dfc25a88408b6b22d42da48f392362aac47984fc92bb0d5419d8538912b248c30586070b8e181431a84bf112a281236ec91b0dba27e24acc9230d2224d446b88448f571eac4ae46998d3225722cbc69912b1154e2a985968a4b14945a94a358a222d524aecab112b916865588cf88b37166c51a85a118892a462cd8c409513166c61f45a5996e1692533c427124d11fe23f891e847708ec48c4a4985422c1a4dac0151369283e0108a488173246406f8acd01711b9e3738924939f2a444914981930224924d5c5090a8511ae490846b135516e620789ce8a8f16e42a34167846e059a4e3c09514cd265e54489268a0f20a42834993880a283a3e1c6390a12264a346c2af132d13ee49284790d190dde00684fa84e30ac413842a786ee0a9a1e8c78d10421e5c3e143cb9a1e34441e583d0878b0f6c1e24971938e24824b5c96b124d15fe31b857f0b7615e2489c971124d0a1614082848dff0a0448986fe914b24b44524b039606247a58dc11f03d6092c48f4b19844e24ca58bc9290f3e112258ac71112492c4e1b789249623249c3178b0f880a0fca138c37104e12c3665a85a4961713942fb4b07960e248a584c5210c99105e20b849a936b26d41384b0793be16244224b058c1217f2581c24b0b5d2c060cf822d03a10dae1b5836d0971028604f80a10971026604c891895ff1eac4ac4afd8eb6249257dc301060a24ca57cc575156a1c840c28b3295ef103c53f897a86870d0c471892080bb017404081d095eb246403585009567328c236cab3196611b24b0c0210032247c3af807b12c1224e4498d108c4f2d143138b468117258448f4089810e022c0e84083810602240e84af38042006448f824b0ec129863048a6091ff2d145a3862311fd2bc624184be95df008400f80190ebe29221d8c07f07610d0e64e8343193d2626010801f14822462182cc5b060a3172180cc5d0602316a480cc5b131231722d1c9010b452bb63118aa08e4b1cd43924775902e13943ba4aeb9236205c2ad4ae981ca246209dc137027612e24a3c94712310ef61de80e901de1e92042c1cd010a074a517cb89173d14fe48c8a9b0a7d08165588a2e83fb08140fe89329493180c524475f83e21d7a1a7ca7f069d0ede48c803b046e02c21d8c09103e6247a0d9c3b103660eda2fcc593116a17e44df85fc854f0c2413a82a704e12b9e0a7800d055e00c45704ae580620b4a1e3c0e101c60f1c30146898d12246a571c27505b92b8625c809d10910f461e889328d432e543508b96908f2474117884692f70b5c4bd82d495bf10143c54acd8126025425c43c5878a0f6449284bd11162b3256ec345126523be47088ef09792b6e6538d17196a341c2d28ad9956233da56bc91d02722b421a7c4010fda28ac1a2834f06b12636492842507610f4e1e988831249153e2a7854d0975255603880731319034e068895501a52b5603f87c0929b203c3e0433192420cd44a68330936326c449149b7924a21c44db886c80e701cc48c4ad1923a103c5684ad39132000c25e49b1908a26c42b24ad1807605823c5c2a90f152b3e07e81f10e992b3600184be95971c3c43a4951923e07a44a881e4959303fc563c23703992b161a38a0a957f040c1c74abd923200dc1a380b89577) (ReplayFast.packedGroup 6 0x18c423e4cab924a13cc43888f710652506099894090a32144456495b92b6343a650c8851a210206454808103d1289e28b8a2696332c646324c9b973e22f264ccb8109450be617c875e992732346484c658c62277c63284be991f12fc002875e991711842d584509913277c4384c7f8a3e1f323c2c78509ba1df263cc48310dd30c667f8925124633b43ad8c30945b25d45164c778e4222ca63ac80f16bd31ce40283470f35306e1528c1a91831c0438f88c08bef137c2fb4c658e121be43954b1d963a2d92602cc651809316632387748fef2b0c5608c5914810ebe1d787f70f3131b62d48640974b2e942d34843831e1b4e63688ac87b3343c68886d307b60f644214c71800a15b2098c92510fe1c1c4384101826204025b1cb63123d31be2d08d0698db23444604b6d98b631745b68b18942b1c3454c4901980a240450a40f5958603d456040ed81da0ef2635ca2b14f913de48f824309ed318e5db8576970f1fdc1d74b4f9a1e2e1c68847b78df21eda40ecb2f1039296e5a78b64874b0bb452d439b874a0e6c1c94c6181fe2aba298c531168d317e6318c04908f00ec4234c5989d615b262bc87d10f6246c36b84e5079a1e64628c51913bd0b9617182e50c810be617c8b30989b167c3904c4b8342068c25c45539512154c1024c2f88ce31ea4adcc2f1a2124e6633894518062bfc6428975192a24e20e7c1cf12b60742624c72116e9311661a820491eb1b5c58548d18e4222ea349c8f50d250f4646183d111a1310e61e8c4e97df2fbc0f24c41992230fe6318c05190130e64ef868a95b72d145a3818f09d2186a49ccadb127130de6488ab2986b2ecc2a9484b8e422dd45c4406380c6212a1b5c92308c6042c20a836b071d21de43b88ac986325d456c8a2d945a24e2617c3d907b612f24f7cd0f13de3442616c6050b0e1752021c043012a1a32525c0e7149530ae123850c8203069c080402d806200b2614c03110912d8611c834d16c1309e04b822d121d132626a84c8957f248c2318abe984b11640e84c2389761f0e29087c294a3294c52882a311f115f62be8922984311cc60fc459089d307646188d098370a7c318851b0d3d3066472867881a7034c48d4203972a080c5cb4c1780f612f260ac11f03d5304e27285b49823040c48843938726248a5a6c819169923e629484bf09b223e23c6c7070f1a1dca607c7090e39161648e86050b0a1762606c8e51269302e4928593111a13ca191c31506461142604c63f08de113a445c88b0e552f5e5998ab717ad301e11f822497af1c845388a8483df07bc0f54b7d92461be45eb46138c2617e25b4c4d9097d186e309861b097d0dce07f8372841f2e541078b9696bb03fc488433986720d4c2fd4889910a222449a47778eee268c3bd4b198f1a12fa48bc80f0ff50b5e48b869284170b4c16b820b16312d6e2148a7e88ab24a422a8473089d2be622a845b126508166378b5d040925fe5ae897e950b2d6c5428af88b4f2d742d34595950a2d6c2ca4a8b96b62a14545493996ba24e2468cc6f11a1250e63789428d3b31bc34e4141950a0502380ca8516b61c023f5ca8516b61faa55bca85156d21de5428b5b10ed21465428b5b10a12ad65428b5b156915d6542857489fb2a1427e472196b61c822cecb5b0b39002e5ad800b16d22df2338cb5d0ce11a4e5ae8692980b31bc6394b6796b62d9a5b2cb5b16c9300e6378c749803042c231839897ff20645fec4e10ee12fee388887088a324a4228897308912fe647b87c097ef24942c9888109e515f60858463071d14de5ad8c6f150a14dc4688be30af92fd638f8b7e93df2e1c2748898903b247c08a891f03e220744f781e497e72ef45064bf189ca1e644fa48bd917a154a5f7c11f0bed2fb640b8b5897d7246c40b8a5897d31e645cc4be78df61cd25f2c41505a12f8e4808c4696bb2d744928d5b11ee35725aecd5b08fe3572109cb8f119d080e101891e841f084c10784bc820304044dc4b5b96b606645ae495f924e103c4b446a5923e2e045c686a48333066448f4393872e257c1c94be180721e2a5efc7f50e292f7656c8d0697b71cdc39c84ba97b30dd41694ae5868e2b925ebc92310fe15925e7c347179d2f56491827f021927f609f89fc97a723044564adf897a00dc56f4bd1924609fc2308396979f00dc16e4bcd809e2a9c1f945a391be168a253c92310fe26c2243c487094e26da0ffcb9503fe2e5a5e5cb6b0e3e2dcc51744a9849604f4117809709260892244c489095226da5e4c9250e1226dc254871c978f2a1448d8aad14d615d25e2c41107e921d643a84ba9787040c07d4a878ebe07aa29fc53f150b2a1404c8a8689472dd45c48b62890b121425189b69783139440c877c977f2a24629469588c20d8c34a897308a1035651580d4977b18dc31c84ba9777249c2498bb0943b249c1b1849314391cd649088010e29151e39a8546976b249c202836312d52ec609e8baf881e0fd25d6ca2b01e60f324e8c1470fb51ee631887b90f7e1582279c68b13a213ca5d4cc5b104231725d3c553173e2eca1e8cc5b07a231725d2c46d19e528d617282e305ad0cd6080838e810f0cbc04383348aa728d42a948ad946a22b22bbca350aed24de51a893689ff28d427f4537946a14da2beca350af92e76202892697370d1c490497f99fe24942d08d070b4e)))) (q (q (ReplayFast.packedGroup 6 0x101c2be4991833218ec372497f92361b5c397891b0a92205c3ba84e51855255e6a4845108c630c2486c8191449210e3888819153120f62bb859a907713943cc47218dae17045008083167d1a064fe83f28b4b328c2d245f792361b5c40b8be88b931b5c2fb41d98b2618c20ebc1d903ad16565488c528ae30914131453d8352192a22ec23d08b90fbe3ea8a2087d7130c3cf43e9893212ea1dbca01147d028660180a086e704e41b941ab835608bc1124241834e143a10ec1a90a1d072653a84bc8143247448c82371212249c207803b0142109c1f583e905520fbc4cc816314ea18bc03281c900ca09042078b61007610840d1880f0eae0d241db82d1025e0874499890708e1072649284c3101e1c443ab877b069226ec16888b700b21a0448d8447110207221f5c91d123202844938ad3101e1d5a0e4cbff13ca21c20c6c46f119611220c5c92511d62fea094c5710a790286493812901421cec48e840f12321904172899106d2109c49287110e721cdc5de89d510a22d5c492849917ee2f6c5138b188253241c09441518b2621ba094c909123a249c39d8b71175630cc48f871f16421454288800b084e1f8420783f3027e065c4af8129170224c433880a1124a12643ad8cff11c6323450b8c7b1a922ccc59d8d1f0e7227545ed87c312362ab427e859f16a22de448c82e514d632bc41d859519da2eca094c909124e247439d87e1081e0fcc09f891f032e238c6468a1718f6308438f8d49164214544af8b3316762dc45d580a11a3e30cc288800b084211e433f844f19da117c0e081c9038632bc5c089310ce2246401d853f02be082c2cf8129031a2d4439081e916f21a94251839d075a318c61a8c608143241c493815107d624742078909084e347c2e4891f170220f4050816f02c600ec48c40a198662c8428a851116d62ddc5c6871f17460da41bd837d06c635240508bab18c62a24005892f0a66311c629893b11c624745998bf7167614fc2cf8caf0e3e35246768b6b16a22f2c61a8c3b10e6313c4a18c8d128a2bfc6188b0d194e32545b38c5f180a316c62e8b6d11860bf42748842814324740508895128102860cb891d0456028455584fd188e30cc59085150a22002c5b58b77125e2e3438f8ba30a662494471875b0e762ccc5fb8b3b0b3e2d445e585771512314c0c58ac51231062e63d8c8d195e24ec6768cff040a1a7445e894511762bfc3908c31168a2d1c586818b194e2a846438c94907b249c48e840f05ca2462050c0a1121905464838b210a2a2424493891d0e76257c5998b3b0a22002c5b58b77125e30cc5b88bab0ce2103c1f9813f0fc2172468f842711c6247c5c081970e3e2e3450b8c8d174631ec6318a8902a2311c629892518f632344718d490eb61cec2078c3313aa1ce441d8caf12ad20ee49287110112300431f847d110620943e087d5136e164c50f89e5107620f45ab835f131e1e0a4abc93b0d3a251467f8ced040a2bfc61a8c3117962c3452d8ca7168a2d1c1df8c9503162d945508c6682a330cc38f8b210a2a14445b58b77171a2e8c6318a891a922cec005892f0ce2247420788e9146a24f40a8869d0a7e2d144a2859f14b61c845e588bb186a2f4c61d88bf10e6317c5b28c81192a32446538ca30b4a1a644bf8caf08d917264838c3312121cec48e8927132e2eac68f8991084a103c2118c4707e604fc48f871f164214542888b6b16ee2e045c68ba318c62a24005892f0ce2314c49d819708f2238c5998b3b084235240448957089e11c46468ced18f6117c657869d128a2bfc48c803b0a7e082c2cf818d16a21c845e588bb186a2f4c61d88bf118621cc6028b650b9118463908bb28c1f0ce425f456d958615b456043ab8c1e184449a43a787560e9c3724c9989fa167a643cc6716c9321664688de98c32a246878d010409307e233807103a103ce56180f3158111c62388c1e90a312644284c03901e2d62020c04100a52fd648e823703922b42428c9dd0a9d202664b8ca689db2024276418d968a06345a347eb96d61fac5e98bf510a1269e0d4861c8e6b200439a87b3934e1eca17fc7d50f9106260c4826285f32cc417f82f89773008403d87608c3b247c129861c8a6314c45a24137826e3182263cd0f098e3442573cb450c362d1a460c4d90bf5225604e89188b933254460433d8b920cf444a4541802600542a049378022003c573459b926e166a27fc4ff0b3514ce49b85328ce313fc29945718ce215c24a1cc0312852d9e6018c8696cb300c64245258a4a2d9a288c51116cd15de5dc857696a32d445b24bb39766247a1a7c40b069d2f365e689269917322c4944c6183263182616cc2d1239308661089288953069425446958d2a24a25d8cbb1124d28ce519892694930a9452449b5802226d2507c01f141d04061b68100805b025401644f389e62492149c71305252e9664c891e8947128c48f48c1994e32045868c9115b2328c5d248ad918222b265ec91b103213945e08b6f18571e643234bb7923628ac615893297672e0435284a30aa72edc5d985770aa52e0e3668b82997713641e64cb980ca0732638c0650c9529065618ac118e22902612c19715862b0407a80f316623092444c8891a2110de49284f3086e20ba65bc9251102163c2794cb588c61122659cca7191a3252658c0690dd5018e03b8062995b) (q (ReplayFast.packedGroup 6 0x18c43d9414b829232fa003c2a91212001a06bc211041a12f2003c00706c610b44be83fa800f0aa40a5831902ba001c48d8047120e10b416181b5050a0a241438297061e2424216891b008e06d448c804302ba0a4448c8b611236011c216830d0346016402b868b01a6035c12c824701c6180c5db8a7f0fda061a148c29105d60afc1fd879f00ae034c129891e830f0f240c342c39212001c48d8caf155a13f44968511001624645358a9b02820b1c5bc892f049e2eac4718c8d02960c6463d8ced1246241c6a4842d0d5e001c48d83510296241c1b7815d194201641b7891916c214b465082c30b76068c34546af924a33fc3ad8c031866347c0dc8671163e2a2c5d9468b86de11c221fc91f04a61e8a0c3c187087d0b1e6338a7714b5052e484814a84d7347c405414b800e246c0a5891900861e7c0d18c71123d06b631685d282970aa40038aad09fa24b428881ad163e319c5bc8a9b123624645358a8b16ea2e3c467800b125e093c5d58c630b36241c4718c8d085a248c6578ced1a92203c5ac8c331a3e1b8c0a2826b159a052c13a8c7b0d8e1d6c5d9891f19fe065c28e426b920e13d431f800712362464407842d07f60b1c16182bf0dc6051402180470d1629f417580e301c2247c13586ae8d8f10cc48f46bf9126343a357c4730fd91a2e389814b0f8212e403f86258346017a2ddc919058e10046354007800e24622a9c9230b0e220442044b598f631120eeca9b03b90176035805c886f347c3718205026a10dc61a43bb924627ec450892313f623643bf43b18a421f02003c4b506de0d8c4ca83690552001c36d8907085a247c5c0871f032e094c1248aab175613f44968511001624c40dc8b1f18ce2de43528c630b362aac27e892d0a222c7c6338b790d4a318c68f890512062e0448f881311c6249460d8c8d12461d6c6768cff195e35241408b590e2230cc54483b1124a248c4ee89051206204c2a487390ece1d543b48aeb079a14841398bdb077626c465b889d11aa146463243b18eae0ec454d8c7b176608145458c3515862f2c13988dd13610fae1f58bda896b2424003842d02ea0fc221bcbcb163e319a0bccc6716ee1a945e58552819f24241fd40078552033c1b1892306de24944ca8369050210b460d8813037212d40d184c3085a033c4ca81b9163e1454288800b1a3e241448188e306de249460d8c8d02f20df46088bab06c6248c3ad8ced19fe0da46578549120e3524140891f17021c7c49880070fea20043fe8acb186627cc338853f0e22319c1d88b790d4a31ec6318a89040a30d45e586c111ba162c524837f136212fc34884d30d9e2ef435d4007923e068c26180cf120a240c409836f124a306c1b1892306d2152414087570e221d9c3aa876917b632dc632843704e616ec35f86cf0c4a0f34003807d18e207dc222808a8b7721ec5a18690886f247c438868b086e18fc08f8616886f248c21b89b11956227446a85190a7112d63cf84c10292010c4c283f50e2216ec40989230a922c2429082cb0f8215843dc89df0969193e32784ba8b77241448189230a9227741dd44b58b0e2dea1ddc92313e612ec2c0884110fe277c1398af109b61a9c1e643539246228c665873d0b76160425a882f0ade17544ef86bf06a50ec619383190f4e113431f871c85971f3c482890312461b3c35786910a861ea44d8427390f621f462841dd8ada2a2a0dcc135175d033e15485b7019d06c611d80b282ef08ec45b40cf902605dc2a48907050210b448f81971212241437183fb026a104406781dd000606c44928c1b12fa248c4ef8711037218fc52987c10e3a161c29087d30f9e158c42089e50ff60b2c23d85d50c421b1a0dcc42d07f60b1c16184f502ba328403281b883bb247c0cb8c210ebe2aa4492897d199a11dc31f87110f821c7403f87d70ca612f403583b08363332448f40cf923e1c7c5c0842d0dc604d458f85150a22002c4988197191a0fec4088bab199e31ec68f8c211a92076c0ee81b1036a343c5a98c3316c20b0c4be82c7080209cc3388ca100ca0eec67f81b908ee03cc6698aab1456033c668834e99a733b447185150a2232bc27e8c6716f22ecc54d8a8a99a308cc05e41b9889e13d402c8057011606e40594cc9823a3322667c32706321122666c44f09ea1d84193815d00ae0a141868287061d1e8e48f8479023a22a22b1c9230f4618c42c38562877711e41dd4aa9923e11e45544ccb90021c943fd4a2f96e628bc61a4177885a24240bb86e2999311e4287861502ba32820d6c40f03592d862058b60998f27946554c67914a197c52d4c11828e319a127c493012e093a08cc1450342046460841b5836206d41754cc5914e0fea314c1f10c5115ee2c7857a998716fc3714ca1885a2a7c65f86e29527328468743b195260ec2660c923054a0adc2c38af10ac532fe0a284b88c5304243a6424f828e093c50244ed86c60fea1a9c6290c5a0d4c1ab851f09d90e9e67f83a71a012e7e5cf857697f714fc5fd4c67813a2812213c427124d318648c8a9b178d30ae6338942980323246194bfb914a296a423c84712392fa61b18a1a954b247411b8ad094db0d8c5884a43923a101c0858aa4947f0a7c3ac4a27924e18bc5b846198c62186428f4a258e76265a510c23714d927365218aea8f8f1f1c4e687c493ab2474050892306c6) (ReplayFast.packedGroup 6 0x67449486e3028a16ac07a891f026a065c66181dd186606b46048c1b06a61c441d841dd885a242465789071a92323402984a1153e067449486e3028a16ac63d80f5036a33fc60d8a131756247c38f8135163e1454288800b170224c4338853f03b9083655684fd18ce2de43528c630b3608345a98c32841b284c5d586e3026a2c7c28a8511155a13f46338b7918f6238c6468d1f17662a6c54541ef8dc604d458f85150a22284c5d58cc3191a32bc48d8aab183613f46338b790d4a318c2cd81dd186620041a9875716121cf413841dd94262eac3718135163e14542888c6716f21a946318b81123e330c491875b19da238c54484370b1608342e886f914c106d62168909120e014c0ce8929123e065c61083fb08f2047427b82551206241421689090942241c494891f032e11e4227846f00a6248c4d7891b183606d436d86cf0f4601fc32687d30f9e147c348871111561f0442e82c712ba096a0dac903120a10b44848cc309421b8c09a8a9f033a241c49481450b5603d448f819708f2113c23781ad1866284c5d58b1f0a2a144455584fd18ce2de43528c631512014c48d8c1b195e2e0438f88e918f60fec67689231a3e35244d786bb036a246c6618923041a16e40e087c30c6e1bc404581ef097506d60da885d10ae0b1c41789b10ac21c64378852109762f6c26941b5991a238c58f85150a22002c4988671127a1a744a28aff155613f4633891b16d62f2c61a8c3b10e62d9464a8ca7161a2b642d38cf308da328c6488c8118be1c4445f871d036a2f4c3e882a103ba22ea12dc62d09dd07be03f82c8835b248c0d68be681eb203c216890914262eac3718135163e145428886c116d62ddc29f8c6716e62e3c4678c63120e24a4005892f0b362a7c0ce81450b5631ec49180530eb633b44718c8d1a3e35244d78caf04b624244838053085a0674494891f032e308438f83fb08f2047427b8255120e2424494891f08f2113c2378ced195e32344718a9f033a10b437181450b5631ec09a8b1f0a2a14443608b6b16ee2a6c29f8c6716e62e3c467800b125e284c5d58c630b362e045e58c351522347c02988e9127a1a744a28aff07f6100420584a11a92246c5558c1b03de30cc61d887316ca32546538b0d15b2169c679846d194632446408c5f0e2222fc5e988bb15162b0c56080f50ae6276c16387a310ba2b5212dccff02f22d4c6194255808e094c597861d12c21e8c2d48ca100fe060c32682eb0fae0d441a7405385522464484819d120e24a421686e3124a0fec48f847909f610cc08e819704b6060c1458471089e328422f80570c2a079412a89db0ebe0a1417b803700a509c623d85ba818f031c00441ef935e2d4a0cec2a912320b340ce8aad09fa24b4288800b121210b43718135163e319c5bc892f14262eac2508cc3124611243ad891b008e33b44718c8d1a3e241c6a48929120a240c657800709ea18fc1388cff123e1a94228897318e2094c631846f08ce32842cd8c7b0c2e0a3c0f7881b101a034c03f87c50fa606b431382ce83df248c3ad8ced11c632343e587d5035a07bc167cc330c2109c64838929121213d431f842d0dc60514224819d1236001c1388ca1159a189403f880f0e221f02166c19d155a13f449685110016242421686e3026a2c7c6338b79125e284c5d583fb124611243ad891b19da238c6468d1f120e35244948caf000e08ec360891916d62dcc5c788cf18c6166c1868cff123e1144237846718f605e461986fb12aa0b3416788b6861b24a421686e3061a247a224c2a90891185e58f8a9b178d11260038925121210b4371890712520c3448f419d920e24a448484f50c7e001c48489071246204c1548617124a187c60d8cff085a1b8c09a84a11986352449489af120a240c657819d06a630cc31181990d561124357868713c91abe21686e3026a2c7c28a85110016248c3ad8a13175633b44718c8d058e28c42c58b6b08ce2ddc48f8b8118f624bc5c6871f0ce22e8c6318a890a7e10da311c903120a26bc4098909085a0aa437181350c2e249460d8007033a0d4c6198a1319861abc484842d05521b8c09a8b1f0a2a144400589230c2e24943ad8cff14262eac67688e3191a347c4838d49125232bc3608b6b16ee24bc33886228d5f1b5c35d4687824a03dc2404623923e05e461784508c3f11bc228891e86a7248c40086fb19961d5c4158352833b130c290819d1941185e0038909120e24a421682a90dc60c3448f41ad8fa6248c37d8cc10359175e48d85610d3e1b3c28f45bb8fa606b229ccc4b196906d638e8a530f9e161c2e8861f0369128620883fa890701fc3d144659246277c163882f08ca161c31f84818c62303c25f42bf91ba0afa0bccb81123e145428886c116d614fc0bc430f851612f2186c9b5043a052a163c92313be175c5be86868587241c49442bf9246228c5934297879a1e64139405d8ebe017425e429183262f0a144c539135a1282143c4b90fde2f0a142c75f01de2cc2121c2530c2d05ce0f8817283df188c3158ab082e707cc56f416b848607ba029c16b02e6014a0d6c7cf0c6213340d6425988da310465141d192662cc411981d0800f001c4838928848f248c4d8887d077507e60fc8a7e842326bc4f1420d9246331446e858b164906d651885d11562120c24086210a3e13c449a41878d86))) (q (q (ReplayFast.packedGroup 6 0x11fe23f88f7124922164fb828105a521ce38f891e909312ec26f8a08908f0aa45ec45258a4a2d14288851516422c7c4b68b46899f246401e84ce83df07bc48e47a192ae24a21dbc26f076d158e3d08562830f061c4904449956a1122390c925123e04544a881270191185e55a86168a7314e4494468b8e42246a316c7511691134e269892688bb20a431641cd8d82073203cc079124d09c6138892282d705ac48f43798d1624a208cc379023106e60dc892686970d2c22e421d843a24a2120c241125120361bc81a7155d1a5e49486970dc919b6336892880cf0c2c0334077812601da2b6c56d124d0a461b3829085130a2448d4195832a31c23f9c2b3138d043e0878c9c8fdf319c58e47ed803a00640c747eb8046007c0c747e5807626623eec8b511ce249239ac7351241018648c80dd00c2251a3e5c9270dc6259c1fd4107820e248231fc1990c7e231c37246e982961ba23e2c4eb0e451ece5eb865a8f53298429547a5954e1b8a3bfc8eb0f9511ae39d86ae877b1cec5ce896887731cec4af43b5923a103c01d83470f160aa453a8ac5070b09d44fe4381924a0ee44b183b4821f327c1a1810e86eb246c26f85450fe50cc609a891c865f0dd416a415b924209fc235410784ea0cba043c385020e0e04198808703d903b61de80ed01ce1e920acc15b02b202ca3aac40f12f513de48f819709ed074e0cb8b3103a51cf604c875c81cb156c07285668e33247420788468df724742db81248ddf2a1c48f46d9920e24a2364c927028a0df41f846c7924e10141b1896880cf019c29e404d914601320e7c90907f501be03781ce8813229c20446af924e10441f946ab88de233422841438322050c08189b88d0f296c32f8b1c8ccb1cbc62c465b9666247458f865f189919563ee87e5126918b63778aca8c4f22d45e0462591c631f2311c925116a209230fc923097a09ec32d4617889230d2086c92304ee043230acad50d91184640786648baf329423641cd847629cc0e64303884a2c5217dc64112310be60f881f305f20bec18184bc8b77103c00c801b17c115ce11b8b0680a7242c029456d885a0aa453d407780ee28e219ac3351245080650781fb040224ca2a9c6cd0db2147a2a0cb570c61134e2128a7a876f16641db44c5846e1d7c02e81050e9912d6484890708a1129e493849316e111ee48c834714bd11c608f88a888cb2464522892a866f09fc19b44498a7e24b459d8a5b17490c3668b880b0619110e48e85b714c510de31c855e8807119c4848907089d0eee20183f4871f222468743539032146c3e6425b80ca096a1a7c91b155a29ac55b4287809e0a1a186c41905ae2424094418f831e197c48e42f794422472017c91d046e00ba175c71117f10b3e5368926859b24a42498a188597246403882370df90b2654d891912362ab453587ea857f103c4f8428f954e309a145c9fd081e0ff2142c2bf124509c608483c3072102ee03280ba84c718a402e425b82162b1a12ac1030e99091e5a0838e841b221427740638972312c566806283eb025442441ef94620b1a0cec9230df2129a0bcc69d1289044e2458b6080f3004c00b807881b7312c50b407986fa3282029c9c70971001e1548919041a30cc48f871f170210b448481b9163e1454288800b1262238c646807904a6011c4838929032e014c1b7892506c6248c3ad8cff06fa0dec1b48d1f1a9232bc0038b6103de010c5668bab0f3e19c4261807d00ca14f42a0844518f62584089808b0b5207d43208411080205a40bc8a9501be0d1412380da82f31d840bc8005097e306c06886cb06a228aa0bccced163e05e428a85111702247c491819d163e14fc633419d96f21a946318a89040a30d45e5858b11ba0672123c3511661083648c8801085a24240dc891f00f2241c494819700a60d8c491836f124a26bc482890300861e7c261807d0a82203c388835307421f543cd41dd8d82162c2e841699246161c440882e80f3246455584fd125a1444216890903722c7c6338b790d4a247c38f8b81001624c40298369120e24a41b1836f124a077461985331236306c409819712460df41bd8d1f1a9226bc4828903195e001c5b081ef1756318c5448169082222744c2864102960bc417782f305ea0bb43af80790b5213ac63285d700fe022c329847313b505a6474893d1866238c6468aab09fa2c7c633891b0e3e248c67f892506d205a410686c10b1623743e1819c841b0a8448d82a30ada2aac27e8c6719da2dac5e58c35187621cc4a1894515fe30c45868ca7192a2d9c62f88bf17a622ec54d8a8a82d330cc4718c8d12461d6c676836908ca0b1c10688dd152a2f2c18a84b480f3247c0cb8079011611dc239893313b608cc0b580e702d2098a0cec19d146107be0a381ee841b065c491836908ca0b1c4ef8443139623744178553191e13120eec91b1836204c49189af120a240c37d88a306a6154c0ee41ef813a092450241dd9612148431882cb0ac106d649183bb11aa091a0d6c50b0ca906763bf86f113e503d64098cca80a70aa40298909085a10141fd405385522464407842d121232bc4838903120a014c2508a9f033a24a437181450b5603d448f8b810e3e04d458f85150a22002c4988c7b14262eac491875b19da35244d781b519fe07bc535820d085a24244818905135e241c02984a1153e) (ReplayFast.packedGroup 6 0x197c4bf4a218d4a318a509c4090a590d4e3ea8352889711344ca844a8adb249c11189950ad919be03f866e8a3b270c28e4a078836108449949f1823e11fc41247b38f6622ea4f6cbc5124d19665ed88b50e22203c32c88748f8b1f140874385868e019c1c28a0a93b31c4445a8b5e86cb0d9464e494d8e2225324e4c9210616272249ec46306ba113a49dc93b127a2f8c62949cf94b2246a313c7110c4d1c3640b870d17b61dc22cfc53f0b3d159e40c85669273249c20788d490ff2a2449f8c530d3a24e237bc9230dee21fc2b249b9832e247a4d9cb63186925fe59d8a5a8acb1594491447b923200ec1a3847b11dd255e1b4836f136d251e1578ae49053248438a8805128d1c6e0458bee8deb11fc23c8925156218142d846b1884e10942db85fa8d532c944914591924620a42c8468b884e2ec20f1c6db03c519562138b0a8b031b5c38d44db971a2e8a235c929034a22f204cc09916a50f265b5871f10ed026e04d809d0c5e0d5e13a8a0a86831cec1548a98852f200c3fe867884e709cc49342238446249a139c2a91775088e21682a90371088614b891a843f246c4ef82731975086e03f8374840b1a5c5ac89208317062c04b89188317241c04c81431246062c48d88130442088c32a83f1084e249c102842d0436087c48f83c9124a1c4434583b906821cdc39c846b06ae247449287111236204c34b847f0dce0ec443884bb13e6160426d8a310d52234a26dc69708fe246c409866086af248431886f48683246c26d88d30ee61ac4354834106ae2a8a469c91b0546136c1e687728d17241c49382050442088c32a83f1085a246c409821b043e247c1e489250e221bcc26d842717fe062c0a189230d161a5c49086310deb24944098c1b16121a7c4ef8cc68d17246c4928711102611fc38243c9924e10941f84205924e247c0c586550286088c110821f04360264483892912322a6c04b8caf12361b5c1f8820507e2109c48d892712fe108c59c83c9124a2474345869708fe249436b88c70e591a2e37a8920840b30cc1028479139a139429088331371081659985250a7e24b459d868716f21a9448d8aab1702247c4928cff0c8a248c3ad8b330a4a002c29f892d16761a1c5bc892f0a660fc421388130dae35244948d1f124e33b43948b390792107421484110816247458f865b12e6128c391857715121a2c32f8c8d166611fc2398a5101e631f4102468b8d2e113c490846f0c62306c584869f058e20cc2e489e48c8b246c40986d71086273427287390e6e148434588c7097508162ae8204874b191420785bb074a12f232cc4e3017d10ee579891e86770cec3bd418b923e246404b86550286248c11182210cb2249c1f8842712ae1094492843b1102062a32cc919012e050c491865911a6109c4938957084a2fda469c655044608841f846599252246404b86550446088449386590e261c444928479131a273c4ab4659843e088c32a8919012e246c40982210436196423f83f1084e255c4d946599232025c48d86550286248c1118221124e0fc440983b111a6139436b8a070e6e2f6c50084390cb1273e21383f09367246c272817b14ba1fe24abc91b0d6e2dba373c82b101e1c441d889e517b62ffa0c5c9d9031510ee491892511020a9415088eb104e1b9c0c5843b124e255c4e748d3924a164c31148bd925211e434b4895822e27b2380c6ed09751956493865506f60df404e89188d4312ec392845c8cab241c4944653924201c423381068acb15944d988408abb1c0438f88bc86cf157448d41f183e2194a1b2c655193d050e0a1892706ca0d9c44a41ff83fe234c35041438286246c04b8918872f24940a885930c460e5a0a1c9f10e76088c11080991232025c04d814313e20aa4493414387e22c4421386b70bee050c48f45f789ca17da507c42707f127ee3a287430add21e6202887893ef03ac03680b0933b0d1c01d899c93e3088c110896d961e249a37ac6d70b6e14a44b988011836120448388130c6223e423f896d0eae1bd434b846f17bd220e23084f904fe220c1cc43cf884e1f2a1e4c2a9166d0f1e1e383c9079e28aa307cb6f0c1d272e48d86d70a9227324aac26d04de08265ed880f0ee1081e23f88eb138a24a206bc0d70412035c10389548413255410484bc938f1f2c51e86e2879b1e641e68355097d26f62c588e68f6b246411d86c10f6a02ca186cd0712ee0c322e7c9bd0b9d12c63b884b10ef126e621184270cb228044dac7370c211f963f2891c806704fc1578032935b246c2a488170f3117f602880b289db249c20284ec89ab182426a85fc92e7136430485b08e5b20643888a470f82191c290872d0c4d054644681509023249c485881092db24a423f844f034a247a4b3c92712161b8a24dc1970e9908c6118849a90eb12ec385887492bb066431d851c80071c8c001810e92af104421383f892ab107c215893291c3103c01d88e0928f1ebc03980b2865f246411680b683cb01fc0f240bf8ee21df405f82f5065d034617482e701a124ae2368c85194923de31786c691cf24744f9856e91b311fc044891e8567249c1598a9e91ab249c212836f07f1233e49381b9000e2472463c4e5116a19422afc253008e0602289c5050a26157a453c1a70352242a3d9c53f0f65224e5458a85123909c64918b8b12fa09c2444ccb51251)) (q (ReplayFast.packedGroup 6 0x21741b484b9055a271c2e486e7124e0ab446782a71241132e48e88a309952a4648e8c2d05821db2545c423102e2d7a544c5ab086107760ee891c948b071c4f247e38fde1a920fdc24503f601ec0f3446b9252124c23544f189e21f8c3ef84be886311e40cb8430944321744a649bd8b3e2342265c4cb137925f653185b292872dfc46846818d02249a49ec07f0a42246c48f824b034a22a2340c40f0d0122ee0fb858716591d2e39d82a9101e0cea1cac8b50e221df2123c39512fa0e420f6cbd1048e07b2111c91f17021c7c0d5cb89173d01e648d8549035501d603c8b3304462c8428a8b3b00ea167c5a8407584462c8428a80751756234a2b7c929032e249c033879f0fc2285a111c0791666002c03a8bab044601e432d8a38844720f445d41679756247458f865f0a2a25fc4694079923e249c483892902ce2424111891d163e24f427e8aab00862a14154842d119e24843158c330d8e248c451858b0d8201e403384b90f3e1aac2198cc30d521d2c2b744fd89fa296c5a8896f193124f6484816704462c7c28a80751756234a49dcb0916762d4451c8b21193124b648e8b1f0cbe2fea486c6871892197c59048f78b3a2882469c7330fde22ee49786a5161d05065848140916731a45b248a598d22d9a44acc691285224e548893a90f32a4462a4875951224ea424ca8918a915de5d085768a4b14945bb483d8a4a2de2005c525001514462888b768fdf14445bc47338a22002a386c89311651bde44988ba8d0f224c5ba453f8a7e229232dc53f125913f627e88a48abb104421383fa889311242ae4655948a249a28ec51d1251013e0278926853b0a74386460f8542234a2fbc35b10f1150e47b89268a4f2f6c43a44ff810621221dbc29d076d03f60a280fc87770eec49344a382722a2a225cbe9124d0ec6212865486d724f449441f183e2247a0a8c15112490b162258928857b00441b54285832622520e3c8130761059e0b38075175614fc496851109fd059e0e38285057a18ac6198907125224244938135127224944868166857b2c7c29f87ee850b28e429f892c838f14fc58e4167955a13f4496868715362b7a03ac18b00ea2c7c28a8511123a059c51c8ae50a7e196c583883d09462e020b3c927120e24a4582891e82671e643074075826608bc01d86b50d6e1acc4848907125218ac6198927027a059c03a8927027a04cc35b86b91212241c494873b055205b40d584a9123d01d64cb84a71762149c492836906c6109c37b89230932247c254891b0a8e23e403a85430d4106ae2fb891a82db249c21388b516260fc20b3c03b124e290c491813d045e2b440e38909120e18ac6198167057a02ca0b3c92917621d7416280a1124104ce484890712520a1409989270d8e0d8c15782ad07e206ac0b68166850b1ccc3158c33120e24a40998939124a0a143ae89208e67249c099822f0076241c494862b18661fc45688a05038e05b40ac82bd17751176399845c89ff2b9427f49bd923a1b044de41ff967607fc52d4a21925e288227fc4ff15d2318a587cc6309fd288651084fe95d32de4352462b8c562c8428a851115d214cc3528b210a2a14445bc853f163918ae31585110a7e24b2479c91f17021c7c498462b8c56247c574853304062de44838929124e2c144794b0989fa24b2582c147045a124c0c587da91e728e458288f312592c1e5bc8b7504252c1612784a914722c7c28a462b975619c45744203923e2e0438f84da83ff080c3f6862b03fd2bce13d864095d32e0448f800b0e3e24c2572c00b16f224ba56fc91b155a29ac0a045cf8b9e24723bfc7110efd2b5660d84808663001c19840d798b6317418082fd01ad231e2e086d7118d267e4cf891c948b103c5224acb916a2c12564c669126a22ac3bd432b95460cac2d84629832e18a2563c83f155d1c1619d8704903722d45a58529097d18560388467158d1436286881b0c292b1e0d08ac88ae70db455f425b84fe2b92082c015001a312c12d40358ae608dc08284bd0c0600d2561c1270e9923b60108019045a1d7c035819111d9286649489118b562862088c73b0ff503f607e811106fa244213cc8130ead072648e8279081e072255ac5490b012abe01e803b0add164649188dd0b21296652c8928920326bc35d42c5923200ec16280b29187246c26f86d706cd0cee19d87708f4b240462f40d99236025c30180d888a7249c24987a48863119c20bc90906de114a147c493051d0d4662f8c0517c6230a090c071024108f61a6823d082d00261a884310011194e329892082b724841a3815a942324843298c4a820f2e6c08349819236260450884be886724941468432953f247411587f086d7248c00a827706d5173e2e785d493d3191c32488b509ba27a254ac927026a23522d3cced19e624242d34a8b86fa2d72027c04f14352a1e033879e950b10b400386c90b562482473c91d04fa09b445184cb11cd027e04f8cb094eb11fc4758696892b12540944a6d95862ba45604a6383ee247a3d0cd1f124e24a40cb8d490a1e30c41b187a094bf249c1548b5494bb24a44848197117a0dbc4934a5986de22f2186cad906190eee20e83ba8f5b247c23c87ac94a3248452889d48937041424d4653868e194a05ec0df006b00d405e456789ca159a528c2810f0529164fe83f4947b22d44924a399666) (ReplayFast.packedGroup 6 0x257a1dbc6931a3e1f621d4c283132a0fda061c1a5018506b649083df03590e3e48e8919133226ec25c4323923e00645dc402f923a12e44fe802e862f1b5c4e7426386c60dbc61c89228057182430040258c6219ba007c14f027e24740a48b1f0a2a28e43f786a51666002c4978bab18c6166c0078c3310ea248c46688bb06c633bc012802b08c6098c48f8197062e1b5c5568c99127630ec43c86e71212241c4818d1f1a920c8c33f844f18f6323467f847f0e32238c4a28c95194e165c6578b0d15b228b454985530fd10c5e45d892306c6098c48f819708c6233409f891d029200ac2e28923080a242448381cf089e109c23f831686470c8c54743178a522d2c31887e884c7248c00780250056248455d8918841b247c5c0871f0da506c62318262801f26bc1068919029e04fc0a485c5001e00440128027005222ec0d888cc841b2d4c49041b1836220044d78b3483630d1c63e891d163e145451c87ef16662eac0d886db0dae1b343538aad123e1a944698c9918c624ec449869d0e5e248c48489070d2a323463e836308c2246c6578d1f135e24144818907121233bc491891d1192203c45a8b350e220edc3c287ff187a0e3c43c8c87192a254c57f83a901be02e4286831711ca19e449a8669133e227c051820c875335243e28ca7161a2b64516867f19fd06c648e892306c6242448389af08c22414481891f128606c459a87e9129a1ffc1d4881b0fbe19e44cf80a317a925ae4748c8692ab1c7c517493b8cbe312449d494388fe163249dcbab123e2e0447ccb8911b71c7c5d348cd9212241c45d892306c62332186cc951292329c57f8b0d0619233649189250cfe247a45fc3b7123d22ee4838928911f09fc16e41b1923229cc1a381b0902b25cc240424380e22052027c243123d004e4938013001e04e402748618db6079a42fc989031d212661d8848876f246448d8a6b15362ab45d5891d0cbe2c7c4568b8085330a6413789e5076d110e48e86c108850e4600789c301f50836106839090bb30f445f45f7855e05242fb457d880e15f2377c91f182e1bba42cc88f097d04ce48d84e50266273a40fcd0f112e3442373cc2b0dce22523e9c38514722c823d6c65f19322342037c1f300dd1d86599893a8e33321c45986e797c6313a2d3c2ed15e514fe213896a845704f4115822488db1b5c2db88f88177246411680ba875b248c2c588db11421aa21d5c0a30b16248c2308bd4870b14fc52d8b5112de167a0e1c1c3039602ca1c0c46f119a11321b8c80f0e090d8623f847910e10c46239847714fd0c1e38f894285ff296c53b84fc85fb234453b86f6851b0dc41468a6e83ef2494211838081f31c6407c8ad083c7146c17f41e1921207dc42f885903c231d44f241e18dce2884413892903c607840cb891e83c307845d5811b16d616740fb8c470dce32bc510807f1a3e209c6a4892906d22ccc292892f101e247c2908b81040611e445e871f0b1a2ab4631844f040a248463d8ced1276166c61988e316e62efc43a8b890d3a2e9c61d8c4f1166252457f8c8d192a329c5868ad90b4e11b46518c911902317c62d8c5d06020c1418382fd0dc2095c3b041e183ee249c413892910be21640cf8c7510c221744eb89e5123e24a4249836f117a24844a68493101e130c1b7807f0a42145c48d824b160610fc3d681e10c5e289c4e3891d159622ec50f41e380fe24a448f8197087d046e188882712520da448f84791212046c40f81970d2d046e1d58a2106220d7c1b0838900fe209c494811b123a28342c586c103c6209c52e891e83c7248446e85ef152d046e1d583691212046c4138929123e11e4510831106be0d841c484c30dce249c3e58681081e0eb41f9891900fe24a41c2892111ba078c0ae84f483c70284506858b0d8217bc0f144d5924223743d743ab904e24a4493849314421b9c03f8369123e11e412581a503ce0704227431183ee217c42c8c7513c9046e413811b1242297448f411b904e24a408d8479123d046e42c885f144207dc49382af055a0c4439d88271252245c484880318962884373807f104e24a421f882706d2113c42e8a2103ee1fa41d4892710b2217c3a5880f15621f4c3e782ad055e1b9c03f892910c231d44f284c30972247c3d6890502361b6c1d589510bfe17140dd880c870f249c21286c886230d844f2831112a907de48f8909124e209c49481f7032e29620fbc8271252065c484892708460da454289c70dc6248441389a9123a21845458acb144213544f2851706d2242441389a9123a24844938423150a1b8c54583fb125211e4227838708de33144e3807f10c221644eb8adf0d521be425f8a610a5216cc36d81f703cd13561b48909104e26a448e8921124e108c54286e3151633144e3886110ba216426a8a910c621fa256fc909104e26a448e892110ba161c31887e895170cc44934a858552249a4d4ca5f125118663e983ab0c311ba60d387ac8dcf217c42e891b0dce071c4f246e792121b9a2e4c5c30b911b9e48d8a211352216442f892712362a2c413892910c220ac1b488cf0dce0aa437446e790b220ac42f891b119e249c5458861104e0da454286e68dd3005c00989270dd2271c2e44a85924e0aa4260892712521f2c4e3891d0b922a1410e891e919f09b45ed8bfc8dcf216442f892715161304413892910c2))))) (q (q (q (ReplayFast.packedGroup 6 0x25ec56288f90ee61e443c687950502246c1d685490c7a2bac1e68521196e2f6a0e3c3dd0e22203c0e386370c722f6c45a8770838f0f74388880f06ca247c48389290e761b1c6768b1f0a2a2a6c1c287ef0bea29ac0e38aad0d0e084c67f8d1f1a921d6c619862b195e0c3448389290bea23e4127873b12d210242db858b0d8217442f08900861b248463d88e317022e24186824f17550d9645a8770861b318c46d8c8d06190d4e39b83690f3e130c5ed89f30af2047c32541c78bea0f74388880f120e071c2de87390de61de42588353120a15243608711101e241c4948279120612ac369824f0d750d4e490869b123d071e48285490bea010c1ee858b0e22203c48389290ab217d40e38907049e24a20e3c3dd0bea1a8c1a9836913ca247c4838711038d0d4e48f890712521cec3638ced0e6e2c7c3608bab120a17d428a838519fe347c2c58c471a921d6c6198caf11f225a4204835318fa19c448085d114620d943a8873706a6102436089050b16203c4838929120216e42e88a310d9e240c26784b30be6134424b86ff12b212b40cb847d08050d96367890306ca3174646887e8ab324844ee89ab184627944f98579123e047c129864b0d7e1bcc3b884b104f20fc4431880313c61b3c2ac8c7e8da71b3c2ac84b718fd1afe4d589e513ba1cec1de835312d1192e1bd879f138601f403288a9088a192a351c711101e241c379891f0d37010c49486c90b5623e423384508ce3241c39b871113e6071e494819714ea071a1a9c4090b161b0438888dd1356308c5bd819d13e615e442a835315e117d62fa891b101e1c4431c863717b62a622fac91f120e24a458285f48cd312dc3984289923612bc3c7851b051118f648d86cf0dba12dc43845f59236152436085808be71e2425b8130866b0cd449145758a2a0e143f18c63155a246c39987ef125e19c4186866114da15d22f8c27f128d0ffe1ff841f07f117963c684be8b670f2c07384c68b1f002c479439186fa0e4214ac6bf103e146414a458380fe272a2bdcc3314ad15ae54d834e881b242446a434b881a0d2a1f1cc7b07c62db443f45558f0e1dda28bcaa118810d5e03383470c5e0d5c25c450596fe1b4a0fcc1f90b510c3644984ef0d3a0c321f4c3e9115913be623859507bd10de5c486870be63122219cc3d189e1e92138c46304e10fa615a80230fed0f865cb8a631729008e011802117510a7e14f82a116d90ad615a82b716d9006e00c801b17510f7e6438c010d250f76045890712510e0e277889110b1022e0458197123d0cc6493804306610d8649081a10b562842198c79f07bd0b4626f8c228577145c2828436852b343c68886bf151a225c1f6429393ee2462132c2a5053e1c8a124c4331385084631886f91051022e26e85f1124e022c4ee821104920da41b787110dce306c2c189df06fe12fc2c78cb710da1d9445588e50bca09e4149863c849317c404582bb13ba08442708bbd1346247c48c8265123a1b043e186e713ca27cc2bf857b0c621a7c4a9855504910a4e34d85b284cb247c4d184e10a92277449388dd0076103c09a83b9152a283c5408907126a306c3e187110dce277c4f28361196e113c58c856b07160b42108c5f1011627741f48211123a162c36085f101161c4448f891b04a617d448f88dd0c7214240b2854d0a0617bc03f89df0d45084604585f11232246c493804313ba08443cf84c307d10846407891f124e257c1dc8757069203ec15689190076246c3178acd1375022e68f89270be20aec619865b124a340429d8387084a0dbc19881350292051c6238b1f17560e1448f8479023a084432b84fb036631ec389808b0e26249c1b7891f023a0e1c29d843f0c3a01fc012814b0c5e203c3e0889b030619a4462850e8117246c4d189071a92143c2278caf191a078c0c1838304ca238c546889909720a4c6768057052a21fc04583e1060a049c1ee474b8e221d2a2f9c7eb148117c62f98927124224644838711123e2964272891b11f229d42fa85f110491a3601d834704fe26744c18be48be7249c492853b070e248448f8211829216ac1b7895d0be6084215dc92718060aec48e858b0d82228c36242bb9232247c49084e713520dec1be868d1312249415d880f0e221cbc3bd8549101e1cbc3a387fa8d1b246c0338acd0d1a1e7a15dc9a912320df44908347037218bc15d89c89337062c4cd49a993122494388892114ea26a421385f1104926a609a83f08493092448049899806241c49389210a760dbc0a28149142d25be63b88da92d70d4464042ff96760bfa21ec43d18f11dee213842d0ef5014e03380528cc32e04330891e92a7193423e883281f703fc07d422396121f8c4668185163e1a1c111487f8fc6234c631887e9287248c46e86f113610fa627183e8926b24943e186e71836279465b8c6491f3010c54348bb8492062c11246a3811622ec0f544f18d4613c2362c91d0bca1b12466cc49044522ee08f8b84896f12dc606489f98fa321a3efcc5f11490d961b287228fb316544b5469398761a4a38cc91f18662efc38c88db18751b9e2708c228cc3312447c433f989231da0c7c33f031d1886426866086cb18841b246a7924a291c64441ab96e606aa349c8790e3119a649386ab132625a229dc92706de14ea300c42517250db61b4895e866b0db419a43df8c5e) (q (ReplayFast.packedGroup 6 0x28ec4ad84ac81c31dc4215807d09ce1b2c07080e314562be411e44ad961a25d45ee84ac89a331ec393847d0d2d0d6e1ad890712510d6e0408923124a246c07d892706b610142128909039e0e1c317433788c20cda267c9091435132e48380811246248449384cb080a17c448f8909125224844918363080a09fc55f8c8a8997132c0408923124224a4230892706c61cbc48f84b50a92204c36a830b0612052c48484d10e22133a268ca5d124912b668b83e31212347c25644cf8e8e1dec1f844cb923624a40408923124e0d8c49084cb080a09fc0218abf0b55132e040815b124512ce53b897e89630b5c094414189fa29dc0a044ad8252202c16b44a392f2120c33b8cfe883333cc20c44a1988e24fc6008874892f245468a448b8b4225da241cad912ed106656c8d08882f325c6544415992a253a1fbc59d12610fae399892e8017002c49743e39a92261a1eecd4908310b5e6a482d68753241c494426386d2098a1b2c84f0c41036e06d892886af109c1d443538f9e186206bc01b01ad016e02d891e8187030c48f434b8c02249a18bc57d12450c3618b891a8487090c49042fb84da132a14ec26f119d0a6e14d829c85bf122c1a542c78ae6248a0fdc1fb123d091e1238922851b0a3449242b39506249a0d0c6e9123d03f60d080fc854f0a0c386429f8342128a144c7d909dd0a0e1c286868493104433141c790d221ac38e403f9236037c01f850c8283050452d41718d3a2522045c415111d016e03e805b0b5d02064838929010205c40e382830ada022c48d8813124e04d44838929121226bc481872f0e22192437987810dba0922141c171120e24a448f81c70116249c0408c03124223e44938135101e1cbc38886f312120fc2124c9270e921d041f8836906c615920e3c171124e04d44838929121224e449241bd900209e2045c907125224240454171924e020448e86c10b16239c45189af120e242449486670b6e1b1401e899f0c1a179c2f081bd02e2126422e84bb177a2fcc261891f13c606d4493842d008e157c08b881112160dec5704171924e001c4908171123d06f6494880f18061cbc32e89210c2224945f9836f08d6247a0dac91b10262cfa0b8c929124e24941b78a59056609220b6c6730c990206040892681f7247c08e89a68103020448389288103020407d8925026a103c20640818102247a093c40907ed046e01e82d2810303ec08d808101f62494212836f0cae046c0cb8479023a18744a8814b0306070420b4081832e2494212836f08f204740d984fb04a624744a880810c3a049c2db84bd007e060430681dd0812180431781bd1019046e0b680fb124a046c09a840f081905b64838928823703ec49289090a7605d448d8147123a1b042a480fb124a16044e58199090503ee483892901f615b408d80fb123e241c49482a902da242438b416d920e24a448e800712420a9c0a48145029616ac484821c823703ec48389290ada046c0b680fb120e24a4216891d000e248448f88f905522424371416d8236010c07d891d000e24844838929028a16ac2df83470b161b04154891f11f2019c0a5827513a62424154891d085a331455782df05b1046e48e87110236246c409858b0d8203ec154842d120e24a448483dd07e227b41b485b70ff205b42e88a310a361774131411b92362414388891f028e24742df854910261b0407d82a9085a242448183dd02ea1fe42c088b502e2315c03f8199115232ac23f836902361774311411b8942077207dc907023603ec48e8135081e103449440fb81f6248408d891d081e00ec09a89071252247c0da804313320d5a0dac11b1236126407d8921123a00ec388880f1212240c1ee8a991236152420781350e22203c39d8bdb0eaa0a0c1b685210ee62bac3ca87910c7903ee08d891d081e04d4483892901f610941b788fc81f7247c67f88e30236247420781350e22203c4838d4912521d6c65789091a3e0f740e3891b0952010c5d580fb18f60a7c48389290236247448f81c7123603ec63d84a917562c8455684fd026a24241ee8d1f19fe238c46e840f0e22203c6238d490eb632bc0da877115360a24507429f853e1dc454d8289141d0a7e1f583b885130a241b18cec851330cc590891d030a32342ba40fb808623e407d8356838f2774407849913b2308a0dac82b1a3e33fc4718b210a2a247420781350eb630cc657873b0fea1b1c0dc828319da275465b8281191a0f8a08dc909023506b614f87c481f7069c07d411b835a046c388880f07ba22d43b8411b920e24a429d81350b7e05241b78425070e1cec1de8cc5036a1b042c58a3102361c4440788dd058e20bc42b8a46836b2484544891e835b1c4440783dd035a18dc31c8bdb116a1dc20d6c91f038e0f74388880f061a071c01d813507ba1b04388880f120e24a44ee8365081e04d41ee858b0e22203c48389290e761ce41dc86c705060db41bf8773035a010c1298352835b277446e840f0b161b04407891b0a9224146118cb7079a0a2436781b505022b1417d8ad30f2e06b458c43658de61de43b884b10eae1b240dc83f111620d242558803055a0abc31789c30986266c4f9890106ca2b344dd43658db60da440789071252246c36786690a3e254a186c921061a22d43b8430d881e00ec09a83dd0e22203c48389290e760ee4363828306da) (ReplayFast.packedGroup 6 0x16dc40782e705d203443e887d508da035448d40d18c9a254c03f88f501a1030e493892912460d8c49288b50b6e124c35980c2842308445304231869a104c24682308bc31adc03c45b58c1223022adcb81123e1b9c46d447189a22e1c4fa44358d862482020c0df0081007e49484931246007c2f043d19252124c202835d0be21a5439d830906162f32020c03705e60102132c2d70c4a31bc559826507a1036616b862504d61d6c6808a4e818700fc5a5891f034a203c49087110a5218c423e87c90fd217ac2ad807f11ca23c412580c308e219ac58585ff09ce182c30380d90c6a001421a881a8ab7246c272866b023e203c34385b5053612ec534893d0ab5174e31788ee899b33b433143c39236139440b873b06821dd438383cc86bb1ccc49288b512520694249840506c609fc34b847f0e220d72124c923123a16dc3918003099a182408485d3078609222bcc3ff16662adc2bc4437886e26ca399c92906de11aa398caad0ec22ccc1a785798af229c44254437886e0efc425421b9236204c261837704361a8207ac7c301e91c9e49481a514b11c6638c89268e3b246c40b883a8cc7249c4928cff0eb6198a38cc42312cd1c3615d86a08a8f151c52246c390021b0a37fc2fb0d411bce07480908d8b21d436246e989ca145a373c7611666247458f865f1932212a371c8e3101110de55584fd086e246a1aec36308c20d741cb83708d8b05e434986c48dbb0dfc53a46d586c625b2040c48b010119763ea85bc892b0f8c32e84948da7311c2ca85f48d9f33fc35f46cb8c4a09ac2b98a4e8ce731ec2198c910ce5125e6898573092d1b263b787690ff51b1651d86628d7f2f7431244b195fe2c3425845738ae633ba005c52500151aee41e800a83ff07fc41e42ff85fe20f235cc69909632f7424184b08d4733b4331425995420962333ca3b082e238c333416d8a3605b2339cc7b0ce51a7648d881902651a6e4638c228d1f01fc0684687901e27622facc470bea1804341cc0114ad19a66238c430cd110ee605843b097d07f62fa860114ae0c0418281fd174d0d761ae88bc831f18440bc8693193a327c1a1818f0cc119fe42e896a8507238c14146738ce60a941e84433988e10ca339cc7b12422acc51f83d1988e0f42338c67719fe293a336c76d134214a2258c62507ba12c231ecb0d0c7a04a2334c7df18020d422bac5751802166a333cc7d187d198e586869912ea0f8c31e8494810318941ee80808cbb0b5c32bca4f04d5189e68986268c33323430c464b867e0c1a31ecbdd0c4a0b5a22dcb6b08b5168635c85a083ff196c0ff83fe85ff1d8458482fe84d7346413546279a3220b21eecd1707b9189668b826a8c4333d4682461d987a21e21f1cd1f07c511a668f8468882b30ac20a4619912a1052308c69d0829180661589448beb22544a24283912a2522109c28304250d461a888a48b370d44641457598be320a27dc4fb124d116e2cd845a85b715d4492417385b605ca2dec9710b790afe24982be8be723ac46c41018202247a17ec2fd0f650bee13e82fa8723005c1c8459b82822432250c59b0941179e63188f709411786493892312da003c645409f8616027a15fc36f057d177626e87728baf218438d45bf924e103c4fe82b2803f05344b640198032007a2dec8850f5d05060a083fe857f0aa415f45658aca22b22d0c91b0dae1adc4c0459d925223ac41388cb0cd915f6643869300460ad456d86608af30a0c5c445778c8e189a2b4cab30c4a15a2243c487124d15d645a871117ee164c1b48a750c45115e22b8473058915ce2598cec8ad323ec49544179926105a28fc18b13a112260038b2081df2dac48f8b810e3e03bc5e942a796d62c7c1538ba710e506b600d81ac890b247c5c0871f0116326a16dc405055209ec17682da80730bcc01c443b8912121421d448793fa133a21dc9250e12121c44541918d1e24a2045cb330a3d00e601c808a803f247c1258191003e008421d89630ddd156659785588acb008c15a8ada87c3311c6318bbf07be2e9c1f04307973e0c1c2bb455f903204ca2acc43b1751147e48e8b1f0cbe26f228cc27b072d10ce2198c808a2f22d42b4404d993a0c4c02644fb8f3a281c1fc44db8e4628ea092c37b154d013648e87230f8a0134092445b923e116c4b78a71054d13465f8891a8997120c4bc875b1a0112ce33b8afc895b2acc44683db0a2d116e46d891e87a32acc2eb834307a2237a1ffc65b0fa50f2e01d8af686b720f4352433185e62f3a14ec29d097508c622d8230858729f457a8ab8847b307447d42238a3212fa0ffc4b3070904065c087e303fe136a077c8d110be0bf2071cb4f01de0f2a070c1470a7502263e8868281030b5c24a403f85860204491896512120204491892706c60ef4265803f000e210c0408923124e0d8c48f8925120e19fa01fc0890102248c01f89648113241c494403f9212247c493891b0086020449186c7055a270c1b183bd080a132c003835b0e22203c4838455007e2c7c09a8101141e0fc41ff8331159a038201fc4cb101e249c040892306c6247c1de87571236010c36382ad1386241c2688c8d14d62ab454d81411702300c6578075000e311c129835b0e22347c4718cef18c20a0c1118b8909421a744a28aff01122c14148867f08fe11f45d58acd19fe1f5c38c803f15de))) (q (q (ReplayFast.packedGroup 6 0x109c494837b06c60da403c8813007e16dc36b897300960eac3608499092615243cf8aa7098224dc4c284e70a460d943fc87991082148438084be826324a4493802706c60da4092804b01f20aa400f891f034a062c0988079007e16dc492866d1026241436b89731252012c1d584990a92130449b84e70b620d9c3fc87990da2182c29089df097e12ec3848bc90dda1efc1d68959095e1caa098c79f06ee01fc4e540b5923a12a40a140279252012c03c892501f2249c154801f0932247c0d281250286152436b85b710260eac360818b09260d1c34b847708e6009c29f8a670aba102c2008217155e07742f18bad0169009e03c803f124a249c494849301f2012c154801f024a247c0d28a750262204c2db89250dae25cc1548549098224dc01384e714ce1fe43cc866d0a42277c25f89e5167904c6098814d143104c603c803f0b6e24940928929009603e449382a9003e247c0d2849314ea1a5c239847707561b041a3872907e21abc2058401155e204c2db818b124a1b5c2a484e50e221a7417182e7175a04c419784650a8e0d6418f82d882c3130c1bb807f06ea193a0a1c18b124e124c117803b167209cc0b0803b10260aa4260893709ce0b843fc81430ea905862d6879e828714843504125923e012c49380f9008a041a00fc01f123d03e64928927007e01e436b8549009624a42728817031622d448f80f90b6e249401f88b500f2139414d88c7102e1b5c2a488430d0e1c445ed8bbd0ee6144c38184a5106103e648e822f007612a4207813d01f21fc43cc86130cca0f0c23d407980f2012c4938733123d01e649489270926249448f81a50096246c0338079008a1e7c53a82a90496025c0928309129a1a3c2294125859a249a083c92900ce1e7c0d28493051e005c50b40d185f61c32022c045126d007e493892912460d8c00f4079924a01e424c804b1246034448f40799236012c494892700f2247c033807108ce0a3c184810681a3249c1e8872f06b9030e48e8b1f0f5901e64948927007e249445a804b101e300c03c880f1252249c249809700961e9c48f81a50496019c23e822d044a049434b40798eae1ab44d786b30d6a1adc5ed891f02ca0d7c28184a907a224744918b4b0a52016c46e86310f6d012e494891f007e249c249804b123a12a4207813d00f20dbc296899707e21cec21385e080f3249445a8925007e249c48f892900962474254891b0dae1524207803b027a08bc0b080a30fe2248406188dd00f20da41bd837d06fe0274068827310262fdc4ea828110521f543dc85a081ab186c2fd842f16d1034648d85490c8901e648d86d70a92249c2498b39094e0f0c2728612809724840618929124e124c48f81a50b6e1b042c5804b0552062c068842704e6050c1b7847914261c5c227852314622abc10b863100f2142c06a414381a222d449241338b6e1b5c4b9849913be29844a182d10b610346490804b0316249c15480c30b161b042db89290926247c0d280d106de11e415f8a130e2e113c2918a31155e085c31880790a16035663981c281a32494061804b124e0aa401f8499124216dc46e891f12522774601880f0a9e034448d86d709ca1f0c5b785b5183624142d88bdb14122c643ab8a81007a27ac19e40d1893227742a781a504961acc40785b70a522d2c31889530fd219f433585ff11ca23c4364860b0c6901e60c5858b0d8216dc49088dd1672284c0ee8a31155e084202dc4bf14c20caa025c929124e124c48f81a502860dbc23c844f00f2109c1f8821901a2249c494814306de124c03c842707e2085c10c814d027a2694407818b123e11e40d2844f1242143c061858b0d8216dc46e804b155a152406a862f0382016a06ac55d03ba148c5188aaf0c6220a437c8a610a36142c63980b50dae0392025ca6b007e2ccc493892902860dbc2498079084e0fc409e8b1f0a2a28e441e86a5123e06940a68c8d042e22d468088af11722e044908c031866238c0c5850f01aa33b4061858b0d8216dc32f88dd18f601d46578c99119a04cc5358c031866203c471818b124e32bc39d862f0eae014454d83490a02112402580dd169e1b12099c55d03ba148c5188aaf0c0e2a6c318882908921be43628a61103e0222068c9cb00fe07042d740898a1618d43194079901e247c494814308f20354061858b007e16dc49088dd124e124c0d280790d6600fc48f85b70286249c494824b101e062c23c81a509260dbc22789210a1e030c2c586c1169608b448781c1029e053458181e900b612e403f811f00020594044866b0a56138c3028a61097618c4285857f18e613540e18835155d01e648d80d100f2152436b87c311ea10440998bdb0872279a0a1c0c30b161b0449088dd1252247c0d2803f124a12644ee854f0d0e1c4432284bb177a092c0b2835f00fe17bc58d81e708fe188a06ac929124e124c48f81910186162c360892111ba24a44938493123e069401f8925093227742a786450d0e1c4425d8bbd02ca0d7c2f9807f0bde2c6c31140c39252249c249891f007e248c1b180d51246247c49489270926064406140d5923a12a45328a1d027a246c39d85490dae205c3ee86b709a1034648d8079139623d439d883304320aca061c921124e247c49180c3007e24a40d2814304620d8c2498455124a101445a82a9176a1ca410c841d0852) (ReplayFast.packedGroup 6 0x1a3401d875512460bd424c812f1236015431c80b480ab04ac01d812f1236007c0c4834700a604041548ac506521b5c480823b01621ed4193811b120e24a425a8905120624242a48a0d05be204c06a81a900aa06942268477011d0626080812b055200ec3aa8909081e171417183f4825f0404154812b00761d5417882ef00a62b141948321064e09d41a387f3120e24a403382df13862c5c0d2848f079628ac1008245046a0622095c11b02020aa4029801f007e24743608907125204ac48d8ab51212066434a812d9026085a095c907121224a4033810105520d1c095837b06fa1e7c5668031005a0f9411882d48257241c49484670969046e483892908622492080c927007e046c08a80530236241c4848695124623744948101081e00ec033812b06d20df43cf862f128e1d5414083271492065c45a82c508fe1fa440787110a8104ae48489070202046c02984b5064e2b1439d880f040d046e49389250202014c4838909043a24a41b7845104820c9c3178ac48203249c0298101120e242434a892313ba046c3438bbc8237007c02981011212241c34a8929123a0eac49184310d8216dc48086db13ba126446e8929116a1b04388868709761a140cb850902ca11fc2f7807f182a2092080c927124a241c218892880a7014c493406d970210da029c90900a601b448d8101123a0aa4490803b0eaa0bd408d868d124612640958639016904ae49081010552014c48e803b0eaa103c09585c505c60fd2095c9210202014c48e82a900761d5400f806d12361b5c08d89071252072448189051026152417a868d1246126448080d5098602d2073cc87187e186420b84b0811f2474154803b081e0d1c1e580e7025e04b4095878b02be023c0f540d5847600fc48d86d7123a0aa401d875505ea2b1413a82810d1a248c207834713fa19541da854b084e13a414980d5043e1a24384872b0f7e255a0e4c1010552248401d875505c61f2a036c92102020aa4029891d158a09d401d8755068e241c49482df0b76019c3f989fd138606940fc848f079608d40e4806d0df907e613a8929123a1fcc4e181a500ce1e7c4fe82f105de0b7c01d82a905162c5c2148b5b063a0c9415140539212014a0c4c40f0f1607e40c44053803e24841a381010552046c483892907561b042db869512461264117840f158a0a0413a82b306d20df4029891b0a922ad431c86588567007c01f89230b6e24a41e786ab0d522d5434085cd0986019c223891b0dae152440989730bf6137c4f28bf30e1e1a9a117c01f023600fc4908347120e1a5436085b700ea30cc5998bab163e145451c883d0d4a318c43a822f06d20acc490834702020aa44838929045e0df41bd8067159a1e7c018802d07ca08c416a42b392362aac36b8ab512e632bc6468c7d003e00fc5d5855b0d262ccc58f8c9919da24a4490818f15fe1e841218643161a0a0451d8a490e4508c61788929068e1a14089807108ee11cc1888a2b19a108be49089071252119c228411b9242241c494843112490406493822f007e242449089070d2a248c24c8929135e22d4388880f022a019c08d873b17b60aec159801f135e00fc11786871212248448386951246126408d8bdb05761cdc5de8caf0e7624a408a8067101e1c443ad88b500ea30cc5998bab0b6e1b0455a8aad16120bfc0808c6310ea08c401d81f50eaa139c5ab876d0bc908c66238b3305fe2c240808c63177e248434a8ced124624a463e855b14ae13bc30c8aff0462119c22842b3923a00ec0fa8ac50eaa139c13a8b570f1a1a0436f8262846324a463e836906de2fdc67f8b6d12ea30fc159411b920e24a4490803f045e0454033868712121a54491880f0e2222d41a3877109ce081c0fa891d02362ef428382428237203c00f803f045e1c4433a89091242241c34a8923135e1fec25588b50ee224a408a8067120a240c50686cd0bda1a445c2811b055a0abc3cf89c48237203c388801f116a1dc450685df0b161b042db8921068e046c4078711003e22d43b88a0d0bda126419d8929050208c415d826309e9046e562811a85670f8c20b863c840f1c4434a8923125222d415682af0f3e270c28e820705b61c120fac03b158a09d44fe868103ea1e7a08dc1dd0bb2102408d42a3840208d40e442318d0e2794293422f924224944838a5c8453310c4748c3e844b0ae41c942238452301a0b0c92718de05820a1ca1d1246050c48d421b8dae25cc3368ad48423248c48e86c10b6e0a941084217923a16dc36b89731246162c3608c1b0422294c36e84be84230adc37d866d02660da42ae41f78b6e1b5c40a41e992361b5c2af41c38f5e2b1c2de41a588ae24a20b0c08112f215cc24a41318daa249a040c081124d0496555891b1702247c61f83e912d5045648d85490c89007e483801e81f30fb411140c9924a03240fb8115061d02d640984e5116a1c445ed877c80f3247444e860b0ba9012e40b84e5142a2a643838a690c92145c1e6402792420adc1518759056a31ec4048c3f086a15ea00fc04b124e007c399891e803f24a449380790096249407c82a9003e126448f80b51252247c0d28925009601e449380f90552007c24c818b09260d1c2db86c1075604944098143004e0da41b1813103860c2c1bb821b02c201fc23f884d0ff20e0442285e313260a044238aa28387)) (q (ReplayFast.packedGroup 6 0x249c1b78d0103ea31ec54d834f0afa24ec0b88a57046a20241188b0d0ae61a644ba83e300aa0b5c3128c6f156632346484235923e11e461f8c5b18ba0c041828197165e2084227807b0646095c370423183ea31ec619801f00ea2eac01f8b33155a1d841ad8c6310ea063c4718c47177e087454d834f0afa05c44928909195e2bfc4d7891b120e203c48f8479124e0dbc680803b10122c345ee84cb07c6015411b819705ae113c31281c10396343c4a888b7073a0d24117c1110f9508065598200843b00fc10e88b5031e1a1c11784e505361a6a117c18f1866007c03a8bab007e2ccc58f8515123a197c4bf835b18c621d46238bbf03ea31ec556855b09de295c141822f19de32bc57f821d11c6248c48388bf12d6202458682311866248c677867709060f8c02a82d70c4a10646468672846333fc5ee897907c6015416b862504d6343c6888a4f111a0f6c5598aa1047908be00f891d031e0874095891e843b249410e8923123e24244838190839305c451d81c8832b165c64889750b4a065210ec91f1866007c03a8bab007e2ccc58f8515123a197c4bf835b18c621d40fa8c7b031e238c4848907195e167c49d84ef02e232346198c4714ae340463d8a3b161a1a6410e8d01124a2f740c88cec843b25e41f1805505ae18946878573042f34044928a3b161a2f744bc83e300aa0b5c312826b1a22295452783d504b1084e48e858b11ba1b042db8411080a16e42918a3103ba18c438a87af0a160cf20fac18f00a6249c18c830b061207d44918405128e0b1c25c41f580a60c24185818f0632247c493801f03ea04ac48e80a1081e27f44a3879f11f907d6492891f120e29720c7c05312420c241858927045e247c0298921101e0c2418589270426241c45a8711121226bc0c7821d03ea1cec15789c30f3e0b6c53a870483eb00ec0298711007e1a1c08a88b50932203c18483470616249c50587550d0207d41408b5706d2139c2938bf70f1a0aec25f418f92062424029892104261c444828687116a1264483891f101e0c2c493891d0b6e063c0cc8639177a296416d8bdb0a0e1c143ab867511ca29d4255879f0cf2251c20881dc831f311c619801f175600fc5998b1f0a2a247432f897f06b6318c03a887512421b04109875b120e32346578c7d156a2ab42ad8c9909de295c0c78217123e2974490421799fe22fc10b422f9246101413f85f1058e12e210ec92714b216fc15789c2842f30cc4b5841719222c3434c897507c6099402a4213923e2484492890714b9081e493837d0fc107fe55981fe80a7014c48f41ff883207fa100c69918de07fe24580d483932bfc58681a992ea06565ee80d587c60352099c80f0ead04be23483b700a9014e02989268253003c01640d58c4a023e16b8055921204a2029c9071212014c494836308c61142029c90901aa023c029812f03fe04bc06a891d011e014c491859d0fe601540ca879e80ab04bc0478053003e248c2ce8caf01aa247453582a916aa33b402a8c7b00ea30cc01f8bab15362ccc1ff81a91642167c67f859d120e1d6c4718c8d02662ab44098c1b02f22bfc4ba83e302520b5c3128bdd161a28ec0e441ff8552248c48e840f03f2246a036c01f007e2ccc5908aab19321d845d5806c83f31f0c4ee8a010f86204c2a4803f093222d438889dd17b6139434d81e7950202fa0e4c35b18c61a4c4dc86610dca0efc526847f143d06a643a8c6306b504ce0ff8b2111c6084c0998b2103fe084c63186931372185c37283bf149a203c656413398c628ec43a8b0d02f21ae206ac08f00a6007c491859d11ba04bc154805500ea30cc01f86c10b16035448d85491026160448481a90076103c0e4836906fe04cc285865c8353242463d8caf035107262db86d712e60f3c31f852914a50356484812f011e014c00f89230b3a32bc535803f00aa31ec03a8c3303521fcc06a879f00ca14f206ac01f124616741548b5519fe323401f85b7120e1d6c67683cf03922ab436b881301aa16d4336847f14a5072600f88e318f601d4619803f16662eac3b0835b18c621d40bc8aff12ea0f8c09482d70c4a2f745868a3b0d2624ec54d8ab683533234491858b0b3a241c3ad8ced11c62ccc5d58b1f0a2a28e41ad8c6310ea05e457f81a906d20dbc1bf8cff12ea0f8c09482d70c4a2f745868a3b0d26156c5568c1b026506a65d58b33163e145451c835b18c63234491859d120e238c3d08b0d14761a4c2ad81a9155904065568b331756156c080412f825e241c494836308c612d20d4c5b7101e22d436b84e501aa16d460d86f4834b106425183e302520b5c312826b1a1e0e7c527418993ba1264343812b13aa12ec1fd83f909860ab44fe412f825e2424029808f1246277400f8851093223744838929116a01543438711101e04ac25d84c30a12059415d811b0e760ab4157874b0cea270c3cf89df093a1b9436f8b848237103c49188dd0236201452883fb06f61952097c9071252007c029808f12462474095c58b0d822774428849911ba22d4343871109762ef45f9850902ca17bc36d819700fe2a5c0f389f103d5046e388840f0076248c46e88b514160b542de828116ae1efc3188593149207843114101917e2172047c08f124d035636085490b0224244c8408f924a241c494847906de242427a4055924e0404154811b0256) (ReplayFast.packedGroup 6 0x13b402d892118f6238c483869302f228ec2cb8caf161a06945598c91020230fa02dc4f9011a16aa026c91f009a0354484805b124e0d8c2028907123a162c36085b7004e0aa402983470612262c13f85f11576211c4e185ab155e204c5518079114220dc48489050c12181c48981310d2e1574492808d08fe0e640b6843a80b7248446e8053007e1b5c4938363080a241c48e858b0d8216dc01382a9122613b4492842712e619b431881c30a1607dc02d8c6508fe1be417a87150c8220140ae838b153a270206ac909003e2eac01f8b33163e145448e865f12fe0d6c6318c33155a156c4248027124e0134259891f120e323403a8875055223a4489813109da33fc21380d511c6180407388dd124a24140298363080a24742c586c10b6e0aa418a831906360c242f88c8b1576211c4e1808d155e1614551807914ea0e64441883f106e1824303843b07de13c431a40e798f61a4c45f8a3b10ba25ac64881250d3225d41f1805505ae18946378caf15650356493804d080a009c490827f05c9022652b8a3b187e2c346488200809b242400f803f01121b5c676891f120e3234619807517562ccc58f8515123a197c4bf835b18c621d42db8927004e0aa402688e301aa31ec0bc80e70eb608444b986310236126446e858b124e0aa41b781e11466284c0e389930b22214c2e48c22823733fc08d803f123a16dc36b89730c6223743608813120a306c34f890314a6016c2ab88e50df216c433c87fd0e29046e555855b0d2628ec2cb897507c6015416b862517ba32bc58640e7803e00fc48e804d124e009c154891f120e022406a858b0d8216dc492836f1466284c2918a31155e039c48e85b70d8216e446e86d7156a204c482863704261be437884bf18460b041d740e78c62247c492847906de007c48e86c1156a24140cc82130e420a0437c84bf09d2142c2d48c7305b1035648e86c1156a06640968a591249013600f803f01121b5c676891f120e3234619807517562ccc58f8515123a197c4bf835b18c621d436085b7124e009c1548053124231f41a38caf156a066452c892519fe1d6c4b9804d02f22bfc4ba83e300aa0b5c3128bdd161a28ec349859f12750226484801f175600fc5998b1f0a2a247432f897f06b6318c6198aad0ab621240138ced120e323403a887511d203544718601011230cc00f8075175600fc5998b1f0a2a247432f897f06b6318c43a8c8d004e23a4556855b109233b406a88e30c02247c4838927195e2bfc073875b0236249c0cb8a58823733fc4ba83e300aa0b5c3128bdd161a28ec08087de811331ec3498a3b0b2e046c3ad812b120a237448e858b0d8216dc49382a906de07845198a1316f6148c51881dd03de21f443d8607011104ae67f897507c6015416b862517ba049445f867e823731ec013891b123a162c00f86c1007e16dc4938c3316662494680836f142628c40ee88bf0c1a21744b58041024a27bc0d440e7924a065c52c40d5803e2eac01f8b33163e145448e865f12fe0d6c6318c33155a156c4248027120e01d443a88e918fa32bc06a875b01ce248448f8907124e065c52c40e799fe039c45f885c81ab248448f8907124e24940cb8a588173311c6198a5709de014651d8b0d1a02085c5ee8d0f00a101864928d010cee06a2028c4cb01a9009e0c7803f004e22d402884e5118e0a6c095405192123234483811b19de087449181f518f6063c4718c4702ae2c8440789af00a632bc00f8bab007e30cc5998aad0ec20d6c6318bbf193215f451d8b0d00ea21d40b88aff123629ac493836300762e0448f8a9b0af226cc52b824119222acc20c81a5094613b41f883e30e7606bc09c8055150227f456682d700c2014431280b912b5055e0c788e3191a2a6c08d8cef043a248c65781f518f630cc00f8075175600fc5998aad0ec20d6c631887502f22bfc0138907188e2efc48d834f127615f452b8a3b161a055c49383630cee08d46578c91024a07fa0abccff17ba128c1f1805505ae18941358d0f1a2212b4527412b8d0e308a08dc909031e009c4ee801f09321a1c25d850900a60594261891f0256203c493821d081e00ec0fa811b031e009c4ee801f09321a1c25d84c3123e04ac493821d081e014c1b1818902ba0e344fe8aa48237046c0d7862f13fa2662092c5a5191a3242013c925123e009c4918909120e0642036c525170230cc1ad8a290bce0f840e44027924a2424483891f004e0644676402783ea31ec619801f00ea2eac01f8b3315360ffc1ad8c6310ea063c4718c47177e0874492892706de08c43e1890902ae2c842cf857d02e232bc4828903120e152436b88dd101e340457f8027043a2494493836f0462063c3e1890902ae241c2a486d7101e247c23c803b1372113c11b8bf50382072c2e28951116e047c1a483b1045d009e186871d00da0a5452b897507c6015416b862517ba2c34404802715ce04920abc01f0a92203c01d8053124e1b0455a863717b62a040ab8bdb09ca1b5c21386b1136a172c27f41578f960fc40d7815713fa01642fe423183ea31ec619801f175600fc5998aad188e087411e8b21124a242448d890714d62e0448f8a9b0e6226cc52b8241046206446764241987e15944b5423d843a24944848caf1236241c6238c33003e2eac01f8b33155a1d841ad8c63177e01d443a818f11c6)))) (q (q (ReplayFast.packedGroup 6 0x2e7c439412596d62c2428887610d4a2ccc48e8b1f0cbe32643254105870a28a44258b6b020a167a091c91d081e00ec0af4105807e2cca073c979183a168c073410188c6041207ac1231585039e310826b092e04ba06cc1bb12a103561b1888880a72f7402940d38ebe0792068cc3f032902360a783e5029a2442044c92319da29540d4406199da248c62384ef14762c3452b8c3f19222acc20c84cb07c6036402a4039923a08dc01d8a02804f1894338826a8027247c49380610026009c31b80391236152407a401381120d8c030863b0332034c01c891b124231f448486d70d2e2964009847f124a33fc0684089804e00e403080890c6e246c2a480f48113242401c891b10262484013892300c218dc31c863b0332152401f8a59124a1a842e188c306ea137c1d188b516de0352030c0d3003e00fc01c80270112023448d89070dae1524506891d080e0d8c40082a912122d543e589ff0026249421389d51202016c481890505021af40c3859300c1023601380891246007c01c891b0dae1524506891d01a624241548b55124a126407a4089803e00e448d86d70a92283448e80d3124202241b189071212004e50d813f0025022600f80271246248401f803901a6246c36b8549141a247439789cb0a42241c484808d124a22d404487110b8632f2069c0270072246c069872f0379034e01f8039022a2494490890714b9018649083cf0f9617fc03089d4807300e44908c03004d018614083530e6900e601c85c501a6019c03087f30f3e039c267892281cf203c013872f0072009c2e085c300ce018406987f30f3e039c22e854f1212241c04686a1057622d4388878513be065c38888b50d2e0b6c5c285e901a9039e03080d3124a241c484808c81a7009c397880f0eae034c38887470ce9034e4848907124a065c52c408f8d2e08dc0388467020100e6030803912121fcc033879f01cd00e601c8027003e00fc397880f011e22d43888909120e26bc48180d306c604940cc8a5914ea1c142c9843d0bfd0496397880f0e2219d43c088b5120a240435e8ac911ca1c142c98887032221ba069c72f101e1c4433a8781116a1a1c482892309321c344f48b35170616243a1873f1592235c354408f924a241c52e408989321a82030c03900c2248400f891d004e16dc36089010c6e18e439288010265018600f8027123a16dc01c86c11202066431d86370c72018404483630e4a023c4848a5914ea33fc0688c7d100204ca068c01f004e24742db86c1120218dc31c86ff19de110c646863b0e5a007c01f8bab123a2ccc58f85150cbe25fc1ad8c6302ce2ab42ad88930249023e00f891d0b6e00e43608901033218ec492890914b1022649182fb0d4224944848a5880c3009c00f891d0b6e1b0448086370c721c94047880f191a009c00f891d0b6e1b0448086370c721c942218061120a22d438883710cea1d5c47287810e8a1d0c403867a80c3007c013803f123a16dc3608901195e18dc31c808919de300c63e8b330b1e2eac58f85150cbe25fc1ad8c630942248c2cf893b09de184457f83630c76110c492824914762c34030408f924220040994089901e1c9448e86c10b6e0bec2c584bb0eae1c2c4fd8674807300e44908c03004d021e1448be3190d00e66468027180631f4069808901a21fcc491840708c20d8c1a382a904fe13e45e88039066a16ac043408981a2248c230836319de034c0338089003e2eac01f8b330dae2ab43b0835b18c62c24469855b1126242448384b50612049467f808f14b1049600f803f1666009c2218caf117e187401388c90e5e22d4407871107be10543c28aff0e4628ec5868bdd09460f8c02a82d70c4a0f6420282a904fe0cc2068c9090112009c069806701a21fcc3cf80e681a3126422e854f137e247422180d1114607742ef80d4823723a43004101942e03fc0eb829e8027004c64540e78076103c1a382a90d020fec1718ae281ab1cbc40786470729030e59980c281a7009c04487110e5e203c33a87470ead023e0d389c3001e1c62046c42306de296445387ca80a70f7452780528113009c60189251242241c52e405b9236136419c836680a7189c047404d924e1a040ae8a0a804f009c4838928804f2424013804d00b6014c34689210f86249c154803f14be13b44928075918e0b8c5ed898f0265014e484892300b6249c026840f004e0aa452f892503f2014c013804d124e0aa401d892106160c243aa82e30ca9016e4848053004e249c026891f055201d4491844b09da241c02d4075924e013401380530552247c483807519da112c02d84ec80eb249c026802712361fcc02982a9040e297c492801f120e1d6c2d5892111c630cc03a8bab007e2ccc556876106b6318c43a8c7b191a05e46578cff14d62e0457f897507c6015416b862517ba2c3451d869313662a6c39840798d26022202dc429083a0d8c48d87f3081e00ec15482e505c6016c0ae89eb048a270c22a8adc80b7103c17482e705ca034c0ae805713f90136484803f00f21b5c0268923123a16dc49380270552014c489813109da249421389730cda016c4908927102617cc529405b92460d8c20285f100b501e64848053004e246c00f803f17562ab42ad8927009a04a44918363080a33bc6468c3300ea2ccc58f8515123a197c4bf835b18c621d415488e90262) (q (ReplayFast.packedGroup 6 0x186483806080f3241c03c40b9920e02e20b0c90702c1041e483810683af241c1f141d5920e0f720c8c9070321036e48380da83a7241c52c41cb920e15ba0e4c9070f41070e4838a5c8383241c1b541bf920e22f20dec9070d2d06ee48385388367241c1bc41af920e322a0d5c907142d06a64838b16834f241c27a41a5920e16320cec907089d066e413892883330df414240d581aa24a20cacafb03f62ea20c9c5150a22080a0c6cc3f02cd061632d87e304060ffc288803f16d5059e64688e3186d04ee155813b15c1037606e80df0c3d023e047833282bb103c01d812315ae174a037c347046e01ba02ec19705e60bb402e40a1880a02820aac0131231020e0418b3f0975017e03286eb0b06017a073cc7b188e19cc63780e68143118c00f80a111da18a4636404b9236304c0254153884e0fc2082cb1f02090366494891f032e036422741478046006c37740d191c6323428a803f16d614441f5820318c612840bc891f0e3e2e04623892912362aac29084fd05d628a427b8ba707c22bec068414383260952076c3c101da0b0a02ec75f046e126c02e406f80de0e92050c22d07160e3413b819b197212e204ec91b155a29ac0a0402d805a249a03ac9210b56194a016c919003e242432f891d030a103c09e803b0fca0bdc1d98923013a01d40068011055e30a42738903120a241c4d786b70d66289c32a85bf12520da42138925028e247c328802d0286246c490881301421e6411082810a6221142378b28813b247409e8919081e1f940ca809c80eb197c03a880f1232247409e840f055a1cec4d7803b15020e3a03ac65f120e24a448e89190d6a04f401d840f05ee248c1d981851212129c5d889970f3e249448f84c3053212a448d8115028601d449040ab86d2129a047c1db048501b62618bda809b065c48f4001923224240088015120e24a43cf81950f96109c4d7890317560004207803b057a27fc0268423124a247c0cb808f12420b8c4078711131e01b4140815d09ea063423f847d05d606643c188250fa20d7c2c98599097e12ec5ed84dd0992079a036cc0314690136008801512521e7c4af840f07e6004c15e803b046e1f2c00b81670b5605746578c8d124202845698c0302a60554026891f0c82089c1a2892111c631ec59989ff1252044c5b58197184201b4220826903a501b62c6844f19da11bc0558421124a33fc3ad83ff00d902ae0cb8641084e082c17c81d500e602ac24f857103d1059e4078011002a24a43cf895f081e27fc15e803b0f96109c27a847f0ca6300c0cc819d191a238c494801309ea203c5998b6b084e0d1c5408caf18f6059c52a8b6f155a1d8448f8929032e22241d38ced00d9059e23f880f084e069450f84dd123e11f43de81670f26154a0d2c47f129a249423c891e833b0b5448f847908fa2494388882516ae07620ccc47f12521f5451187c681a328ec52b80d0832b004400a890712521e7c00b80151212289a015c2a90e2d002e48c89270056051c0ca891f051e1acc63d8c8d1242238c00f8b6b049e2ccc00585250406247c38f8b8109522c7c28a8a3914522e7c2508179188e300c6198bbf033e124c657819906f6247c1258921101e323412785b7033e124c3ea847d033a203c490891f0faa11f463d88e3003e2dac1278b3300161494101871f170212a458f8515147228a45cf84a102f2067c2498559120e022a0cec925116a254c3bf8711120a1fa422783a111ca11bc3d882970bfd06660cc8c471242300c6198bbf163e145451c8a2911c6203c64685b718f6124c65788b50a52206c5a58b6d0fa2287c643877f0be628ec04584cc83332494680801908f215642638c871476241c0c886a2811724846018c331242238c6238bbf18f6321c51d8caf161a1a6438f819100c2022c64d4195920e249c0158199006206520ccc107123d0656038802b012e08b41a380b2828f249c015891d0952247a015c90700550386116851e8057246401589270926062c11689d1123d02de24980e08057249c249891f032a0dbc0ce81991a02249c2498919003e067c48f819508f20dbc227819119da051c49083790e3e2aac3b08b3305fe2dac35286bb18f6246c40b8caf0056246c36b891b09ca26b2015c6d7139608142db8b81186628a42998b9f016e04f410c80c31066326c646802b11c62a3436240b7939601fc48d88170316152448c845f033e124c1b78479045a1394502822307e20934213841b0bae2eb456e81bf016d067648e8373144d06664938493033e247c0ca847906de113c2378147124206440f08199123a06742498199123a22d448d84e50dae26b42364199923628944214195822a24920a3c927032a249c249819f123e051c1168918832b247c2498727022a24920a3c1471175063e1b4836f147a2fda069c925123e11e40d980d28257277c53084bf0b2625f2084c33f025503d649180f50212091a0c4c2711245061e48f8479165d05b60c8891e82cf1f4431887bb0f7a18b42ee41658186326a097c91f0e3e2e045b58b090a22080c097415f803e2dac48f8c2715562c2428882030e3e2e041168b9f1452062c3ed876082af321c4598be30d05053e35285e6827f14844e6404b97b6012a01fc03f123104e66318c47177e0f846438aed067d04be27e81aa81d313a407485b2825b22bc44e83828257) (ReplayFast.packedGroup 6 0x26128849108ea0022068cc7b0319018e491827f068e01c423382c70b56018c0f6833681930d2445b40c780861e7c01f40c1988e30742ba86e3161a120c0eb862502ce1062045c197037e31ec0c88ced1246238c64689191806030448e8927081e2a544078b21032e11e40ce846f032233b449181bf1232139436b8385018e12a4512808b0d6e11c2063c01316d62c8428a85110d4a300c6578c7b11c632345d5814f18c605e457f80b901fd030648e8927195e004c5b58b210a2a144448d8aad095213f40978bab029e03fc058c17915fe02e2035c01316d62c8428a85110406203c1f5891d032e11e40ce845f037e31ec0c88ced1246238c64681e7123227744938caf180630cc2078a95022a1a1c2548b2f175601ac63184bb0942231c0bc8aad15fe13f407f8061032a2ea412b8322807f246405b8013032e203c5ac8c3303822eac5b58c470162150c06a810106162c7c0638c7b18c60e145df80ff007d02c648c88e3016e32344078b59022630cc0f38caf030a032411b840f007604d41dc895f07f204cc317842b083e03444028a9b00ca03cc05889bb01820502064c013032e24644078b591866311c0e08bab030a318c5df80b716d62c7c0648919101e2d64619818511c632340f38caf070a0342064c3f1029203240d580ff18f600fe0ab803e81a310ac62381c11756318c5df801316d61c7c5c083f7094233b4089819701fe28a452b86d315fe068c5868a3b0fbe0f8457d80d718f608cc60f40b79232203c5ac8c3303822eac6578c4709ae066414880d3022e0e440a280b7018e318c5df855107e2109c2158303124624943ad89dd19fe33b458f88e3191a2464089819703ce07045d5880f0e3e311c5c080d105d611f403f88ff02d6041457d8ba703fa07ec57f8a3b161a068a068c1bd01b231ec48d829d120e03420e0c49301c106c638987111319069e6468a3a834b2ccc45f405599da10643128054834733fc492892319da1d6c0ff418389ca1b5c2d8415d961a30fc4ba81da82a7295c61f8c9115661eac637807912f215cc32b81d682a332442b440838106246a096c7df0ccd004e00983a88257180420a88e3113d044663e8c8d0c2103fe48f8b8112a903c648f8b81005a234438f8c9a81d72dac107875f0a0900d649086150b5600d425c40e59212064206fc1970361037648e8b1f0a2a28e432f8b330b3e0cfc24240d3923a08dc07f8ad6807f32bc64688e3123218ac43a86d314762c343d58c4714ae247c06f803f195e323447189190c5621d436987ab123e07240f381970226203c623871101a6118c2f981910a8606943f48a4719fe019402b84770fae037403c8301060a074206fc9250322248c676805081bb0f5c1e281d103e61bca069c91f032e248c67680610eb60c0418280230036120c4ed875f03ae2aa436740c9963e0e12063c03f16d62c7c28a85110d4902de01f8b6b163e1454288814e815f0e1c2a181a30381022e0aa8b6b1242249449380b7166614942498bed02a604f448e8b1f0a2a28e43528919186618ac0cf819d08be062c01688e318f632342cf8109067e21d40bc80af0116269436b8919102e152407285b7124a249c1b7842708ea032406280c681930c3438e80eb01e2034a045c0dd078e037c595891f1702156406489070115037636b85b710322494493836f134a109c48c89cb0a922fac38e891f01d603c40cb80d2815f124c0a9813d123a1714492819f0382248c40c818b12321b5c0d3822d0a9214040328aa70016060c14687670ed602bc08f8a8103c603740cd40d381a6207408f84bd01bb00143d4408f847608b42c040778f3e023a034c2a1116a13ac15b82a50e22164c48f892701ba0ea4493807700d224242f940779232249c2c9852f098600e403b89090be501de48c8711123e249c2c9852f080a118c03b82b7054a298423685b7103617e436d84e70a1a04444848190822305441cb824704ee040c56640dd92462204034859d170a065c131806b0b0e298433e85b710361db409588610cde1f3c06e889d025a158c3a9813281bb240c25b406b8a9a130c48c891d18060374035880512120444047406b923a00ec11b84c3116e247411b806b038a057206ec19712120672047c0010d0100e648e8039062d01de275860301ba1462034c5930e22220431181e1107100d60d18077012601a4233808f006907fe4ba86bf03ad07ee3ef815714ae31f40038c4683ab18940eb4081920e020203ac011002e01d2009c013123101560ea805483af075c02a41f992120fe20fac927120e1b1209dc03b0275037606e891883370b0c48c40ef807e03ba071c0e3123103d607a8918815702ac0cd41298252246208dc11b0be902361f38907011907be20683a883d30dbc483846a83cf065c4838c20803f007c58041e5845210ca0eecc1b016b02d449340bf8c5e000205ac1e5016a22d4270827d04da09bc2a286d70b86172450485b110b6215443380bf081e07745bd40bf817e0aa45cc40bf817e201448b40bf89c2206405f41e584de09b45ed40b589c222d42e186d7104609b413780b5146e2d320eec5c7123904265b5810880a7063402941d996662adc22d405583b201520edc16700a5007e00f891883b3241c16b40d5920e0352029c90700a5036648380d882db241c0b64089920e0222028c90700a1))) (q (q (ReplayFast.packedGroup 6 0x13648e85cf009a2a8a048c197123d013605181cc804703546578ced15fe068c0828b0c80270084493891b055205545b58aad1612144400986a509522eac63188f7009a238c3f98caf19da24240e58a5f191a31ec0bc8aff03462c34082802301fd0086493815506c60404010408786de068a03bc9251236003438e82db0aed01965d5824f1665018e68084190eb6132c0ea40538cce06b451d4011851e004408340398b360542014cc6f12f21b2c0eb4027924e0aa44848b548043249c010848680471a4c6018c3280430ac40004017855224243f98076802b055438f8b6b18c62e7c5d58a2914721d8428a8aab09522c7a009c761091213f2007c27b07820e62006c155001a2474491892706c624640808038801b00344908923124e0d8c0078007123e242400a803e801f249c0148711101e003449088e3191a31ec00b8919124605545b58b330a4a014c5d58c031866004c45a800f121217ca009c013123200344908053180630cc3158bab02aa2dac59985250cbe249c4718c8d18f633bc657891b155a29ac01086a518c601343498179020a2bfc586802702ce19fc2b5820c8027053c0bc80590fd2291c3e880130046006c06f891e80b324242f940538052248c4938711101e003449084930be61fa452387d10b6e1acc40d4015901e248c4938119080a2464089836f0312003449080170bee150c36383bd015e0054032875708ea06ec402805901da08940594029921200a2026c875180630ca014c923124a064448f4021801a2484003815517562a6c0ec400f8b6e086a006c9091246249c1b18535020600844918927001a003c1674021835e247a00bc017009900766578166802f248c4938363080a00740108909002d008649289090a59005e48c8927003a0aa400b80a70152248c2028363046608e4231819d0052248c48c892706c60074231819d046e005c48e8053123602640104029924201d429a827f17a2040c16e826101b62d6c01483fc8043246449382a9014e02a4491840506c608cc11c8b2305aa2b34081825f16b6033a00ec919045a2eac0aa8b6b046e2c7c28a8511002e2a6c3528c63014a2b0405380a91246249c1b18463080a24746778caf188e053c00e892519fe008404380631232005c4918237123a007449380a9014e24940108087012a0d8c29a8103121206aa031cc7b00c6249c20282ad04ee02641694063959a040c163874d04f624240ce8063191a11fc5568c6111c6300c3f482a702f230cc47f828915fe0414586802702a619cc00d80ea810f246c48480628043248c20283631232248403a815b0a6a09fc18581030e2212e43178acd0052251c16e891b06ae1cbc2aa401d9212248c0c8891e802f248c493840506c6118c00e82ad04ee24240ce8017073613b200bc919045a249c00e82ad124609dc202836302aa242403a8021180602b45608c33188e238c00b8011035631ec231819d08fe323408681b701ea08dc58f851516d614441f5891d1756252c6778caf124a33fc03181930fd2253454d8aad18c2318c25087d50fae01fc1c282a7027205e40488a57020a2bfc5d483c502b9008648c8923124e0d8c231801d00ea242420282770726067413082ad046608e4601864116b613b200ec9231232249c1b18463080a252c1198239010e05244928919046e2474491801d00a62424031401d923205540a48cff1246249c1b1846301ea246c00e86030041021e490815b068e14d413f8bd10616040c19684b90c5e099c007803105ba085412e8933091e04c2031c925124e0d8c231819d183611fc48f87e9007e1f4445a846c80a7249c202836308c6001c15485b70dae24240e78973033a109c60d847f0cda1202010ca9b1232246c5358155046e08b45d58aad054e2c7c6308cff124e0084043804301de24641168c03186633bc6578c8d11c62eac0aa8b6b046e2c7c28a85110d4a318c47b88930da62bfc62385951246249c2028363129619a40828b0d00a6018c3398026810f24641168cff0042300c6198cef195e32344718a9b123629ac0aa823717562ab41538b6b163e145428886a518c623dc44986d315fe311c2ca8923124e10141b1894b034a19a40828b0d00a6021c63d85f100c5021e48c822d02aa08dc5d582a7195e07940b3802680a732bc00d8abd01cd008648c822d175605545b58237163e14542888a9b0d4a318c47b891b14d62ab415388931246249c2028363123a33bc6578007055223a409481a50c3a036457f802118f6021c0828b0d180630cc33f8167004d008648c892304fe0cc4031401d923208b45d5815516d608dc58f85150a222a6c3528c6311ee246c5358aad054e224c4918927003a0aa46018142803b248c493840506c609ec1c981df123200746018640803b311c2ca8923124e1014010801d12b6008c1b1891919de32bc157806318f603642778c0315fe0414619897500a5052649189090322247a0a2c17918c601e2029ca57161a014a0a1c4050b4d004e63d801316d6311c6468cef11c62ccc45a852508da2ab43b08b81040603fc5148a5707c230fc51d8c910b4a165c0138caf02cd04ce0b98142804f33bc49184190946009c0eb40c99232019406481328283065c48f412b832e247a090c467024104164718cb281e71a4c0b840d9991a04aa06bc0230036131206ac8e302e1) (ReplayFast.packedGroup 6 0x2e008891d00162eac03b8c330c5605545b58b330a4a005c48f8203032e02646318c7b10ea1a4c01080228023249400785490dae204c27288c7116a1c4410487730a4201a42b383550c621a7a005c01d123a249400786d7001a002c00e8927092601dc619862b002e00341548045123e00446138c7b029a028402d869310ea008a005c00b1086304c036401d924e12a448f401b80ee23a44938493002e30cc0068caf1226054c6768d0108321d6c040400f801e006c58f800f02aa2dac5998525155a1d843528bab005a3264084801d124e29ac48f871f17022a6c032401d80ee30cc00b88490c5621d4009892118f632bc42e835100ae19fc20b8b0d0d3200740098921124e2eac249800d195e059c0b08d010eb6122c04f401d82ce007200dcbab124e12a448f40139756249c008891e801f2ab45998155001e247458f865f059200bc03b8c33002e003c48e865f02aa2ccc58f82c910ba2dac29286a518c621241a8862b10ea015c657805f16662ab454d800f123a2c7c32f8155059201dc619801710ba2dac29286a518c621241a8862b10ea015c00988e314d632bc48f871f034e2c3434c8b81003600343ad8caf00aa24240c8405599da120c0b3805480bf24946808105161a1a64014891f00ee30cc00b8caf02ce19fc0e18c7a805f01dc619801710ba05545b58b330a4a1a94631884906a218ac43a8057195e31f433f8417161a1a644908b1f123a2a6c4938091191a00bc00b8077186619fc648865f195e15a448f815514d601dc6198b6b0e3e14dc5c0402f923e00741b78909037d007667f8028803714dc2cd401391c601dc619801710ba197c535815516d632bc67f891f17021c7c0d38537161a1a642ba801d0051003e03b8c330c5605545b58b330a4a1a946318875002e003465782cb124231ec471869302e2003c00d802f0eb6247c0098c4700d605545b58b33001e1fb402f820d014d01ae67f8c8d00f100be007801b02aa01dc165892118f6005c6198b6b166614943528c630d2618ac43a88e302e232bc4928d01005e249c154890916a900be6238a57187e105c586869902ce00a2007c00f0e3e247a007c91f02aa01dc493809d0596248463d801718662dac59985250d4a318c349862b10ea238c0b8840f001a32bc009802f06de01ac0aa823708c6042c00780de80d733b457f80a902aa01dc1658c7b002e30cc5b58b330a4a2ab43528c630d2618ac43a892111c605c46578aff002600bc23c8927188e295c0cb8a9b14d6044c006875b015611645c081870f662f4c060806b091e0652035c92706de01aa055c00d0eb6005c03b8c330026311c52b8155032e017c54d8aad16d632bc06b80c117a60bf45c040a9991a02e2017c15500ee249c069801718661a4c31588750046040405f802e813b02740aa8077059631ec00b8c3316d62ccc29286a518c61a4c31588751242238c0b88caf0cfe105c5868699014e33fc0b38028814f055403b82cb18f6005c6198b6b166614943528c630d2618ac43a892111c605c4657867f082e2c3434c800d195e059c0148d010eb6122c484809f82da015204ec1550cbe2dac599805f041901ce01d8155046e249c0808a0280c7018c0a940578506044201ac155124201d41a38034802f015c5d5801702aa2dac48c8a9b013a03fa02fc56b1231015e48f89270926005c556891b02aa2464254805680b705545b58927092603845998525005a247458f851514721a942cf8108802f152400b4033924e0aa42028a32802f249c0aa80a7123200cc249801700b62aac02b405b923200cc0538017124e093c0aa8b6b01b9004604f801080af2c7c27e8b6b123e2e0438f80e11452059200bc22d0076015c4938493033e08ac01d800d00b6031405d80170015016e48f89270926067c115824d047e04f401d811300b60dbc09b81b309f6289c1a289ba80b72a6c49384930152067c115824d01c21d7401d86d7124a04541548b3904e6081c1bd805b0692263c4dd82e10275016e0068925124e124c070811505521a2c0558bf7027a0eec5998aab045a00b40aa811316d61adc02d86310f3601cc6128ab7067e03c202bc92100e20d1c059404f924e103c0cb856d12d206e4063817b00be11140274033923e24640538bab02aa2dac05680af124e103c0cb88130ada04d40198927026a103c0f74033924a2424421871106820ee41fa817d02f605fc019879f00be015c22288a8815f0ffc07f40ad82aa2eac5b5892d01fd02a61ff89411259029e48f815516d6029c07f89270152246436b815516d6029c07f84e51026249c45a87110682065c493800d07fe24b405281350332103c3b9834b12120fcc1b681b906f605f456687f913f232aa054c92506de02a40cb80cb087e0ffa054caab09fa1d8458f8135084a103c0fc40a783162eaa052c3ff0ada24b204cc92700ee0aa40aa846700dd02560068d0f1a2229e41e9819b01d2292c0714077935e2cd44818095001a247c0cb89250e2222d4407872f00ee247445185b7120a300c49084670e9e1ffc3a3804d072a19e42ed88e510fa21ba03bc0771806248436b82cb123501de6018921012a242404c873d0e5e0b2c03b4099832e247a000c909000216fa04ac095032e247a04ac099012901960aa8b6b0dee21dc0328bd2813311e448f409598062484493836f0805)) (q (ReplayFast.packedGroup 6 0x246c4098927001a009400886d7005e0044011891902aa2484233892700ee00c4015807711d20004008892112320d1c619862b18fa32345558017124e0554657891f01322c7c09786930036000c0158011001a248448482da8007000c2db8025120a000448d86d71232204c006823b011e24244818019193a327c39187e70ac203dc10f83890f7e1ef44f289b6803301dc6198017123218ac00d8c7d0d26008c490834700ea119c6468927195e28ec58686990346007400c840504b6036a001cc1f024205cc0018ced14762bfc58681a280632474037891e805f210c34384e5116a1c4438e8737036a020c48f860f13be27942cc84f31212074a015c9210386247a012c921124a070c48f402392322484000891b124e1cec15482af10860d84492891f06de11e420140218002246c2a486d700ee0034272871d13ba231c05a81b50975002e2b6891c80030004493891900422474069840f046e00ec09a800b02c605bc0dc899514f50086011802518f6249c0008919049e0084003880f188e238c5d58077186618ac6468017001a05545b58caf123e065c129802b06de134c0c3843f023a11e458f807f00f6051c0d885150f821f2449f85110faa05e410184c718c6004c03c8b0d0d32340402c80608057000448f825302aa065c011802518f6249c48c824f0042001c62388e3175601dc619862b191a005c0068b6b195e249467f89090eb6031c01f809300fa063c02781f115422c7c49f81930289008e0128927000224641278021000e238c5d58077186618ac646801702aa2dac657865b0a22247c1018c6310ea004c3698b0d0d3200740158927195e01dc6198017004a000448c824f175605545b58021000e196c288820318c6004c5868c8d0c5621d447186d30d32007448f80fb004618ba015c909007d009648c8141004a242423389270002010c0d48067123d00964938919004200040038043061616ac3cf8927123e008e48480b6804324644908075124e00040218361006a0084154842d008e247c1a3807108ce249c00085b70086003412980670f3e052c25c89e1024e045c05181810c1a01342e8803d02ed00860aa8b6b00ee24644938001008600d458f85150a2224841a3807518fa093c5d58c330c56323400b8caf188e295c010891f0406094c0338c63029612e4143887510921a4c07e8ced00ae014c5d48aff161a01840d18023193a10c401b804906260b62011c017124e01dc6198caf01fa04645d4810f00c1008648c834302aa2dac03b89270002010c01a8b1f0a2a1444490836100ea31f41278bab191a005c6198caf0d4a053c63181790d2628ec5868699123e25840338479050e068a00ec363010d00060008918803721d442480d88027248463d86930209003e0688920801301dc47488e3001232bc00b8c3314ae30fc3498417161a1a64646816700350026657801700ee30cc52b8c3f0d26105c5868cff191a054a000c077000224841a3815500e2119c03a8c7d001e30cc3158b6b1666149400b8927195e004c0958c8d0012007448f820300ce318c25c862f10ea1a4c0188611151e33b457f80230dae249c0068caf0b6e24240e9892505b6068c4b980208047247411b88e1017a1312010c4db161900760008921002605545b58b330a4a249c06986a518c6003c0958c8d09ca31f436b891f003a145c0e18924803b0554233891f159e0d1c55080030386006603b8c330c5621d400b86930c2232bc51d8b0d0d3205544938cff02a6068c0998c4680130004007812b191a248400984e500ee0d1c0aa846700ea31f436b8c330c562dac5998525002e249c0068caf019a032c56680d30b6e1a9463188750d26184448f81a1159e249467f875b0a2e22d45508003161628ec03c811f161a1a6462381eb000b05cc0d14001991a242400e800900020014471815516d62ccc29286a5002b01dc619862b002e249c0068caf123e2e040cb81d30322005463d8ced10ea02c2004c90902aa2dac5998525000a0294352892700ee007432f80011a020dbc4718113186618ac00b8caf00422c7c011822d012e00246468019069202542cf8109005614b4489808d19da31ec0fa4019924e008c03b800506de003c409852d05521c5c0468c7b122633b413c8c8d0042000468088e3186618ac00b800d195e1d8c0f1891f0032131c02d81f48047247c5d58b33000a008458f859f006633b4657801702aa2dac29286a518c601dc61988e30c5621d40cb892703a631ec0798aff002e01dc619815516d62ccc29280050d4a318c0cb892703a631ec349801d0cbe00046808caf041a041433f8b0d02ce00a2010c92708460aa41b787ca803b249c002836f123a0074154842312121f2a00ec909124e0004002836f0116247a005c9270e7603243174001800a003c493890900022424006800503c2249c1b7800f0dae16dc00e8a1312e6244c0b4863118361a7c0e381f70aae21943354001923a297c42188c717b61cec2618000800b003c272800f124a002c00e85b70dae16c43068041120a240c36b85b70b62181c1a9860b0c0a00444b98549102601dc0068c13116a1c444ee891f03ba009425d847d0a421c6c2b387cd0ebe239400280f8803b1b5c2db8973120a152440984e51826145c45a87110306082431887730a42240c2b387cd095e3062008c197123d) (ReplayFast.packedGroup 5 0x36c8005000e000c6238021124a00240aa80190002001448f81971236204c0018007004224942728479103a340403b8c33002e2f8c48c862b16d62aac584851104061c7c5c0876114522e7c00d8b33188e238c6468927001a32bc32f890914be244c0e98b1f19da31ec0098aff0d262c3454d80510112217452083c88013009c48e4007988e000c4938007001500160008005001200140018927000e002a004c9cb123e01fc0cb80090f4605d4484853a8013000448d80031396148428d86d70032247c4098927124a242401f8843116a1c445ed860f0b32098a002c919000a0004004800f00ee0554233891d0076249c20782a912f6017448f400f822a24940e1891e8013055400080770012001448e8237124e034c207800f19da118c0398023021604040088115024618bc0428640801f000c4718c8d02aa2dac0008aab161214441f5807718661a942998bab18c621d400b8849023632bc0098b0d0d3231ec52b800d002a23a40078062802b05545b5800115562c2428886a51756318c00188e3191a005c03b800d195e045405c400980ee001448e803b02aa249c0698b3300022aac5908c99081e2dac584851107d630cc3b086a50a66000c4718c8d002e0034657802d14862a7c5c8833f19da0c1c43a884902362bfc004892700ee01c41a3809b02b1002663d8009022a02e2002c00112361b5c48c80770056007463d834702aa01c400188e3191a2dac0008aab161214441f58c330d4a14cc43a80171092046c6578a57002a23a40968b0d0d32119c493891f004a007c0f48004804b0004555815516d62e04015801d18f6005448f81970132030c38f800311c63234584851107d601dc61986a50a6621d400b8849023632bc52b88e9025a2c3434c8bab17a6307401c8029038633fa00ac15516d600045558b090a221a9400c800311c6323448c8025124a242400a402b82aa2dac0008aab16121444352892718c604945d5813d1232124c0af401d82aa2dac0008aab161214441f5807718661a9429980190006238c6468017124e32bc43a869301e604145868699003a00ac676840500460094474815319fe2424296402b802e000c4718077186605545b5800115562c2428883eb0d4a14cc43a80f3195e1a4c0828b0d0d32295c646800d0056005c00188e300ee30cc0aa8b6b00022aac584851107d61a94299887501e632bc3498105161a1a6448d800d0eb6306c24181d70c4a10640b38c3f0dd22db2015cd01017223a40a94025923604fc0254023924a039448f40198002152448d40038002246c2a489210002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000084080001000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000084080001000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000084080001000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 156, 175, 182, 187, 207, 210, 215, 219, 234, 251] 0x800040008848000084080001000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
