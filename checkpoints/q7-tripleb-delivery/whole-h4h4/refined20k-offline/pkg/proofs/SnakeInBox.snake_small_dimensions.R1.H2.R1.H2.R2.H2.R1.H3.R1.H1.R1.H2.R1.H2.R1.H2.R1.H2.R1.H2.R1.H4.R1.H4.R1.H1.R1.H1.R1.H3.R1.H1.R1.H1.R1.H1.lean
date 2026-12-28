import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12681c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe95cb252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x120810)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13623445883) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf24e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd7da8248)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8d6a236)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x87)) (.fork (leaf 0x15629c51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61d439863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11f80e)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe05b9370)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c456831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb4d62234)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x114197) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121892)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe65c5388)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2cc51833) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2844e895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdbdb024a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12e25449883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xf4de2258)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc357f2fc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xdf5b736c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd259d338)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcad8e240)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15626c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x128820)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12c828)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc758723e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12789e)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11018f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x20238460881)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xeedd63aa)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xced96242)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc8250)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdcdb224a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16626c49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbfd782ee)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12d8aa)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12620c09803)) (.fork (leaf 0x1161a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c871) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd1d9c244)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc9d8c240)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b839) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd8daa248)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc658523e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8a1)) (.fork (leaf 0x15224444809) (leaf 0x13583a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba372)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43b875) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10613f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3945686d)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd55a3246)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4780f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f460881)) (.fork (leaf 0x1822844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xee5d5254)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2b45588d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xcdd94242)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe6dc638a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744681d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdc5b124a)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d88a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xf5de4258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea35469895)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc4581300)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2444788b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11a804)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12a8a4)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x1622b4558a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13a2444688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be36c678cb)) (.fork (leaf 0x1722dc4c839) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe5dc4250)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59833) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744d895) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12589a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149862))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf3de0258)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc7d8830e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x124818)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x12223c46889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb7d68236)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12b8a6)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1de3ac738e3)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x129822)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdd5b324a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xf7de825a)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e2cc53897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12689c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xee1cc33857) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd159b244)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb155b2b4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe9dcc252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x120890)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc024e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd85a9248)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb956b236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4e01c)) (.fork (leaf 0x16629c51883) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf15db256)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe0dba24c)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x106a0b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd4da2246)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb5563234)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xcd593242)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d639471863)) (.fork (leaf 0x15a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822e45a839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe6dc6250)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2844e88d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x73066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xf55e3258)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd2d9e33a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12a824)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcb58f240)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce39471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13683c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1288a0)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12581a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a228448889) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbc5712e0)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61cc31853) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x115195) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc758730c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43a859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12b826)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xcf597242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x13783e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe7dc838e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb2362)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc05792f0)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x10c16f) (leaf 0xf75e725a)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be36c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e29c4b837) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdf5b724c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722d41c835)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c336)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac71863)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb255d2b8)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xca58d240)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe45c124e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd95ab248)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba56d236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5602c)) (.fork (leaf 0x1c62ac51883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf25dd256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1101e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc6d8623e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d1)) (.fork (leaf 0x19224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12781e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43b839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10b13f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4246)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xee5d53a8)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2b45582d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xce595242)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdc5b1360)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbf57723a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4d82302)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4561234)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2b4558a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x121812)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45b839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe65c5250)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdb5af24a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbd5732e4)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6604c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf45e1258)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc8589310)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x202384688a1)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148689510))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124898)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224447889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb8569236)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x122894)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc738e3)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844f899) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2e45b837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdd5b3364)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc157b2f4)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b452825) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xf85e925a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ca277c7bd15521eea275c9e30dd613aa251c4a313e1085610a89ec88c30d8c230421f843e27b2276c42d13e913ae4f1886b0b0913a617d84cf0e721f0a273c51713e113964f480f707d6057224ec2a90939138e07b839689c3278c11580770175137e19385f30c3a17aa26ec185043d136e10f8a45043105860b089e889af1efc55287c2899f1f3c3e482fa899316244f144c786ea12a62228428894320b425044a790c6217450044a586060c1416b44a3852a208c250c83105f5127e2c689e2893b0a8c16b449b93d6111c04181de8933291c33c4497888e10a224ac7e50fd20b62249c42909230bfc17e82d6852b27c440f82951045104e3f1841285bb0b7417182e6891f3a8c75943ff87fe338a246c3ff19c1122e1ff8cde89130ffc66e448787fe336a1b7c36f17e912161b78bf289030dbc5f8447f86de2fba23ec36f17d903ee07d8be688f703ec5f2447781f62f8a22fc0fb17c1117607d8bde874b0e945e4445b874a2f1a22cc3a51789115e1d28bc288ab0e945e0445380162ee21fdc3fb16cd113e1fd8b64884f0fec5b1442587f62d821d1c3a316890ef61de8b3488470ef459943e787ce2c9a1bdc3e716490dc658b837106f62c22210c3711609107e4f084d688332774264441793ba131a20ac851155a2152209c881109d10464f18045016d103e17c82d6881717142e38a0088131cb448088d4811f023c16b4403863e142c3f884fe880333d43a58cf687ff335c0008cd882bb05744f443fd92ba23e21f8cb3d167e0eae28a89f0810b14b404289ea874b2ef41938bbe81f72f6c5ee80f993d203e407d89eb0c1e27ca1c9cbcb145a2f321bccbf717f204ac4f4436f97d20d145f5436d97562ea45c08a291705002e0058b97174d002e1fe83ff07f62da41fc8b5b07e22d2c1de8b3b07560dbc1bc8393074a0db40058eb11d5e2b2a005c00b15b10db61b68ae6874b0e94578439387262bfa1bcc379161d0dbe1b78b1e87570eac59643ff96fa2db21fec3fb07f20e8c5c98b9517022e0c5b68b7916ce2d645a28b3d143a2cfa1b8c37115e60c3c57a437186e22bda1fdcb5d06562d7a1fcc3a307e22d221d1c3f907f60e8c1bd837116322c6c5898b0716122c0c57b81eb15e90fee1f38b2887f30ef459b43f187e20f9c1d58b2a87e30ef459c43e79642000c59143bd965e0c7c59843ab86de0e8c58e436f86f20dbc586437987260de457e4393874a0e4c57743a5874a0eac7578ead15910eae0058ad6874b0db457243a386de0dec585436f86f20dbc57d437987260de4576439387260e8c7568eab158d0e8e0058ad487270db4571437b86de0dc457c436f86f20dbc575437986f20dec7558ea915890dee0058ad286f30db4570437186de2ba41b883791d4e3a94560437980162b3a1b8c36d15b90dbe1b783711d523a9c561437180162b421b7cadf06db277c56d400b93b62b32004c00914d6002a1b5c00914d2002a1b1c00914ce002a1aec00914ca002a1abc00914be002a003c009149a002a002c0051422001a1a2c005141e001a195c005141a001a001c0051416001a000c0011412000a193c001140e000a18fc001140a000a187c0011406000a17dc9e113ba27f2173c9df13b627ea16cc9dd13c227e216bc9db13be27da161c00b13aa002215ec00b13a6002215dc9cd00150ab64b5800a855725a40054299913e002a14bc751000d0a563a7800685271d3400342918e36000a147c71900050a3638b800285171c4400542898c2e001a143c615000d0a163098006850717a4001426d8bc6000a133c5df000509962ee800284c7176c00142618a8a001a12fc543000d09762a0800684b714fc00342598a7a001a12bc53b000d095629c800684a714dc003424b8a6a001a121c533000d08fe27e8002844f13d4001422389d6001a108c4e9000d083e273800684171394003420989c6001a103c4e1000d081626f800683ff137400341fd894e000a0fbc4a3000507ae24f800283c3001c24e800483b7001c24d80048397001c24c80048373001c24b8004836b001c24a80048343001c24980048303000c248800082fb000c247800082f7000c246800082f3000c2458000829f000c2448000829b000c2438000827311fc004413788fa002209ac477001104c622d8008825f115c004412188aa002208cc4030011042e1ff800882130db4004410786d60022082c2950009040e149800482030a4400240ff851e001207ec28d00090386145800481b70a2400240d9850e001206bc28500090356141800481a7099c00040b384c20002058c25f000102be12d8008813b042c002409b8212001204cc1070009025e0828004812b0404002409381fe0012048c0fd0009023e06c8000811b0354000408b81a60002044c09d0009021e04d800480df0264002406d812e0012035c093000901a6048800480cf023c0024063811a0012030c08b0009017e036800080bb01ac000405b80d2000202cc0670001015e031800480ab0184002405380b60012028c0590009012e02b800480530154002402780a60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27c2134c00104d11b2641189f08d8f1e344f746c18f1627ba35fc32701b90dce1ab83728c330d1430c46bd863e01c205ac0b513c502fe05f89e2816f02dc4f140b98172278a05ec0bd13c50b1e16389ee80570c3c015416382c627a2162c2c513dd10161cc89f287430e844f9439f873e27ca1cec39d13e504361a2810c86bb0d74202415f82be27a20a2c14513cd1aee09f89e680cb000c032413b8276279a35cc14113cd050e0a189e68bd70c9c2f541e383c627aa0f2c1e513d5079e0f389ea859f0b3c4f742cd859a27ba164c2c913dd191632289e68d6f1e0c4f746418c82279a35ac78513dd1ace1b589c88d631e244f740098012273a357c6d913d910ae21589f4843b08744f644db89b627b22d6c5ad13c916c618f84fe8b5f16c44f245a78b4e27922d5c5af13c916a62d489e4898b16ac4f244838daa27b222cc6d113d9109e0048482808b254421d88d08087011402189ef098a279a1f3c459084e2ecc5da836d172e2e745c383e716d9109e5cb8426827b04f44f346a590ca1052157c2af056a0b5a34fc9f3089627cc07b83a48d2b278c372851309911a2e02a82e68c2f185c58a4427884e2e82302c6051ced1a1e3028e7487e30fc45a045d98bb22d4233fc9ef007e015c164467b8f0e27ba33bce5112be394a172cd4905ca352a33acc7f0d3e3202339cd9710663662337c78d0f16254426189e70086278a070c9ef058e0384164466b8ef20ac44284665997a093465d4663991a323c63f8c8118e62924635465f9a921f446a546598d1627aa165c2cb13dd194613f83a08c9f03dc1cf464d93de0b3c50a82ca8c9327ac225808103bd135626a89e48c87250c2ee45e3899e178c17d416582ca27a2254c4a913e918fe4f180bf142a02ea31ec44b03bd18ee4f581ed03cd18e64f6811f0452087231bc3ef022a0f4231ac4b70f0918ce30e862505b10936126870513c909364f6824d13d61c244f2462d93da08b42a046238352069c16b45ff8a56169a019c03313e9173608f85408957279c07382350279114e4f7820b04461e0a1fcc6270c520b621d2c3f30b990e8e18784aa81cf039c2ff89e6872727bc3ad89410f190dbe3f887ed05b103ee4298ab1109d002e1c9862306de03ec1de8bd9074a002c5b683a316ea114c1b68b8a8017114c1b683f9171e2e940058bba8c470de46014393982e30543118c050726301a311c3bd17aa11ec242845b86f230021dec45b0c46109c5d283bd07f22e42311cbb7084e2e5c5d04427877a2e345b683e786e22dc21dec37107462dda1b8c4270c4618b41de83e70c2e0dc2316c3f11685188e2ec8b528c2f279458884d51625185666480071995184e68180051a09184668887791a25183e4f28dd11122374a304c6091c92254c723460993de182472389551c9118264f38e4707c63922302ce73087639c2227ce9306d63a521fdce9b00123a721fcc3a316f60fec2ec83f916ad0e8e227860507e20e8a302c5d916a90fc659e83f113c601ec59f437997ee0de44f6862b17f1100667b840113e60a0467a41df83be27aa2eccb4d010a2d3a2e9cba9175617642e982fa8c07350c6ab8d591a92352c69e8a591a69180625985848bdf27bc3b2886b096a1e122f4c2fb06560b9a2f3c277055e09a22f2c76f09ed178e395878c8bc321c44368a008bbf1a6c34c84ce8bbb24d455789308bb712cc25542f185e21f444f743a99c4e0ea471445d791aa2a8446b425593ca095412f85a88bab20744f84183830627fa2e8c2f305d20b9a2e7c9ef007e0bcc164409193d602442b5c08105cd103e4f580ef0ad50bd617a840e83d307a44f5442f885e27d206cc30d01b20c4a2e6c27f072d172e4f3811f07b604fa2e3c8af11620b622e2c64313cd10ee21d89f48b4727942d5856f0b3b16dc17d4189830e062416b459b8dde08e44f343d387a60f5c4ff458b8b16278a2c9c9e7022a16464f380e502d6050a2c6c1ef01ca07622c4c18900e1160e3b5877105b115fe05080a505ad15de1c2838305ad15c61ea83d913fd15be4f285ab0496169a10bc2170442292c36d456d903e27c22b5c1ef03cd02460ef81e5012215a60f882e68acf08ac11e86d28acb389c4828e288ac720e441f82fa8ac322cc49741d792821d8449841d383a6286c0eb439b874228c41cd455f90f62214500455d8cd2199c2adc75f05b1156673c84511cf5155e35386a11401155637586d28aa728bc0b145518d5628022a7c8bd11760b62299c30105ee14ca2a6cc331891152e63f81f519011526443885a8a8f1484348454594e616c22a1c82713e1150610b89ec8a7f16e432487128a7b27a40b38a3102c114ee4798aa511ed14e62fa85ea8a6f090c12b85ac8a6b396c1ae8e5c89f327b412484f88a671d6442b4085810a2792298cd6d1afd14be6ef83571bc1146e73e851a8a5b0dd421445238d2a27aa280c5011d0d146e2808e84886723fc47e8a0084331d8c3c2403388662904214403191ea27ca017c9ed043228fc10a402d805a278c01889ef10d600bc4f38033128e148c018851b13dd148e3b187848a371cc44f8451993d20e441c681628a2f17e417d4515831610ba281c9ef0f0a2aa43c145019d020d8c74144fd90d613da27dc9e30dd6161227cc9ed033e08520b3c16713d113de443885289eb064c10b44f38f961f3450044f18e96)) (q (ReplayFast.packedGroup 6 0x21d612680850b4d21c64518033088627ca3fdc0e301e61afa2c4c9e301461fea17cc2f901461622437c0e3021e1afa436c9f301ee112c34f87c30f7e0a041fa839683e327ac0f8884d8102078a425c9f10a16268441b484393c61b942da850d10d6132212ec25304ba16b2420c9a10e62234a29cc61b0a7120de4f887310e4520d64f1850f0b6a1322419c9e310ca143c2da86eb099120c617d84cf0e761f12417c8d911ae1cb42fd82fa9057217c43484329053229c45482d8904f1b8c31086da8bc7178c4f748258a421a6c411c523151a1a42408c8a71021208605487de903f240448182fa8a3b147427f43ab8756278a40ec24d04921b4a2a9c9e702de00fc09f41e993d6079c50f81e882c327a42a98160902f18844a189388fb30a9405387d890231c9c2824809848e09444ff4807806a029c089802a811b09ec134408b811a022c21448058d9e1b6c0cf88038dfe27aa400c9f5088e10a43ffc1a503460b5a3fdc9e3046a01dc05b47f7849a092422c47f58df61b7436947ef8222045c22c4241845a090436947eb86fe0df416b413b827628cc09e47e782d605bc17347df849208b4088822087370e6c4f94589810601dc2c446438c42190a3eec9e7046a038c09e47db81be0b9a3ecc037025a00aa3eac87513e11f4e15b82b905ad1ef627986a1099d1cfe39f86fc8e87219c4f8428d85220a3436b47299b4e362c6b78d768e4727c4430856c8e3b35cc6c6471b9ae6361a38ccd4f1ac91c5e2008d388e2b349469c46159a4a34fa308c6150c211c4e6428c9a8de73214650466588ba31ba30bcc5918dd184e62c8c7488ab115462442f385e63092304cc0b184918161798c1e8bd3302c60f45d9890e1ca46cf4487890e1c8c6c44487890e1c746ba448788be1c6c6b3445f884619946a844238802184c69d44018802108c22f848719d910062008d26884714fc2118719196514fe26c87171939136623e8715190d11f622e871318e1117622e861718b5117622a8609189511561bc847d18690de6179845d18410bce22a83791819001e37980070a7d0ba617987d70fc20ba42f4448f938a13621b8c3710e850fc61b88b9d07e217645d8445586e211542478b9e8a6b14d4302472b8e5618123d9ce251c6d1ebe7118e368f57389471a47a79c4638d23d1cdfb1c1d1e666fd8e0c8f1b36f4245478b9b2636aa3c4cd951b511e1e6c98da88f0b35b46c047839a8a356a3becd471ab51dce6a38d5c8ebf120469843ff994e0ffa3abcca907fd1d5663e8c908ea731ec648475198fa324a3a7cc5118c91d366298c668017002c620474b801630fa3a1cb9d08a90dc63a1837116e51d0e5b78b8887f73a2c1fd44859d120fea23dce8b1d1d116e7448e8e877b0ef46144421877a309a005c3bd001630aa1f3c421181d0ef63a1845b090a11ec1f383bd17ad1d0e2108c128e7b108460843fb9d1a0fea280ce7f0a01181673686048d0f39a434345359c8a14d2395ce430a691236720848c8c1f38fc246448b9b9e122a244cdcd091114be6e5852f0c1e3762297c52f1bcd1ca66c287239ae21c766b1871b9a9a199669b86138802348a240ccf3090111fe678847e88ef33bc23b461199d6117a200c4870c22184c674840119f1184e3098d068c23184468a43ff99720ffa22bccb708ad109665a84248c2b32c421144878e32121c30a8caf0cca32fa30ac61519991c6664c871799061c56636871398ae185e6238609986211f660e845d86f2302222acbaf07e10de62ec837908fa11745e78bad08a90de61bc8bfa8bb32e6c247cb6f17090dee581837a889f2c041bd43fb891e0fec2278e9887f70fec750448f891e17642278e968bb30fec74f45358a6a39643048e4e8a6b14d4731448d891a395c3048e4c891b14d4730448b8916183c6ee448b8a5e37aa244c4890c1e376a244c52f1bd11206240848908023402244c6131a1d12063088d1c88ff11fc240840119fd12063098d0c88ff184468d447788ee11fc2008cfc88ff184c68544778c22346222fc45f08ee100467d44778c26342222fc6111a2d0ffe1ff845f0cca331a22fc61519a9115e24684570cca331222bc61519a5109624584250cca330a212c61519a1108e24484230cca3302211c615199d1086210848107ce2f4c23b442186f22ffa1f8c3f108fe117c22b8bd087e30de45fe437b884a17641f8842306f6108430b44c18982010c4f147119b86370443389f08e1f22444f245db8c66160c16c84d30bb5124e4fa84430925141600087690e821c7227fc31f0a0a13fa038c31f00ee01c2328c9f3088619422f3c0010bcd1c3618785da8a730c9c29c470b863e020c0384589863e162206ec327024603cc06e43fd863e13fa13ec27b13e609f41fe430193ea0c0424b44dd93da08ac26e44c7898e27d2384c31314a20c522c3c65d0805127e0368061062110c603180870621086e4f1858714ee127a0a0c9ed0a8228d410d413f93ce04fc5158140885b27d42188a5d085914de29b89e4813f0cac04f4705886227d2214c42913e90e5e1cb89f28d271a4c4f5468f8d1e27aa348c69113d51a3634689ea8c8f191c4f346fd80021c72377c8f113e51b6647c89f286c70d8c4e146d791de27ca23cc8f713e50dae1b58478817702ec4f145858b0a278a36ac58713c51b4e36b89ec8d9f1b4c4f646cb9042) (q (ReplayFast.packedGroup 6 0x16762da859c941b04f404a86ba941727942628a790b5528264358852940f04141734a0593ce17f44a1864094071db44fe411d8072047409e487b972e0db230fc61f09a621ea4fec887109d261e4f480ed02d6058a483c34505f51e364f889870d950f9e33b8c1b13d2279c603897507ce308c61b444f889e241a388c7110f1914be388852e8e7b19dc39e4611928a1842200c677128a0dec2008d3e88ef251423b44d98cee0dec26c8ca088ff251423f475f928a1d7a210c677084127ee33b83e685e70dec33b82f2877b19dc1de44238cee25141bd84228e2f0dec33b89450e2d199633b837b0cc911f633b837b08f9121e1bd89450cee121a22fc37b0cee251422f8d648c0b0dec33b86048a7f19dc1bd853e922b0dec33b84d91935115633b837b08a90de633b837b06f10db633b837b06d9117633b837b08ba31d23a7c00b0e9d1d36005874c8e57113c3954535889e14d2246c44f0919183e227860e8f4724543d14799922a1e62244c7110911122e3888dbf091527e648a8df693ef24546fc40f581ea1afa093c27b0619014e09e80530285048e091812705ad01464f1835500a1278607b81e693bf27b410e8a27043d27762a58c8c8d9324ec49f8a0089e327cc17d881f0e7600c2140c28109e1191e3658a9d0d9117164f38647151217124edcd4905d2352a4ecc9e306aa00dc05b432598fe07ec640431d863a0c944ff49d785420a9c16b49d593da08ac0a0451593ea111c28a49d3975616f45d449d193da04a44e7c249043927367188e330aca384c70d49cb93ce12cc37a86409393389c4898e28938f0dec33b8c1b08a90b8616f82e113fd2716440885a93871d944308850817b278c05c8a1b017912be26684af074527064f4824901ee05924dec2e51a7a347c69449b78a021a1c28d89ac936b11cc22c46718cce19c44fa89ed136702a41158473028126c648283b313e5269e4a089368e971c9c468400b8cee1d2c4d88c1912f6269c00549b18842002a4bdc975180924566f688771bdd19de5e580e71799113e33b89f3122a27a21bdc97b06f61304227497b93ce26c41bd897b13c6130c22749b193de113c023837a935f21e44f149ad9d220fea4d3c3e70779269629285b09347018c03080ba87d327cc13f83e9072d0e961d289f29227244c48882fa87eb0fd41f58932932b04a4095893093270d841a64991893e10c405f498f810a14ac188498d87ea0fac49b498b910e27924c4c27f06ca0c5a26fc2d90a9e183426f419b93de21840cd45f393ce0b6431985f3041d238e0f585a6840b16b410285a68d23278c2db84bb11c629d436a45bb93d6148434845b98b7216ec50048e391c6278a4c3ca770a85168e4f282fb09a2168a024c9e50b6a14842d6402d805a0124015498587d60f424c1c9ef0d821b1c261895302790ff629283fc852719ec14986b4930327a402789e907e603dc093815c90f321e44f8497f807200aa039c07f00e525f62e085bf1401259e4b386c6927b111421a407d80fa01ca38fc9ed049224f212bc71f0df9090e12b82430b51177e70d8e2c82ef30b40bb8c2e8a8f31fc3548c8087e330dc61c8975180a17a21b8c9eb099e177c2a3436d86e20db41f8497b889e010c1bd49799a5234f2325cc2d0c9630ba4bbce27122638a2028c0bb00a202da4bacc2d02e630ba194cd97065236624b9c30f05ad25c67028e1a8d5b1ab417d496f88b612124b6cc5518b917b631985ec92d731fc3568c808ac7365c2b18d9884b7150c12d856c8e6709ec1cb419d87ea27a20cdc733042106460cd819d05ad063e0c7819105ad25a63df8aa30f811a7626887be8bdb17b42f546978d2e1a724a5c94b13e5259e53886c0914b27ac34c88a492cb27bc398839292bf110c4df89f289cf139c28980b692ab2eac5d4894f818e0334173494b84f60e6a34ec69d140125266c78da480e701cc35e494599ca22e4673493d82520852495c04f100d1ce610581ff0b51191626782fb0e721f12107c641041e191248dc6331261246670f8e30922f1d244ae87c4922b39441fa8e52920f1cac30785010d0e116c28d848491f7010c28148f98d360bea47bc24f13fd23d662e8c7291e719ec54e86b08d231a6c34848f193de133c17d872d072523be468828711b112c625883a291db0a24142869291cf27bc4a088e58e62084635a82110d8d238e25d85b70b1523764a088a3105d23364f88731134215b2465c9ef097e254435a48c98a4e16c2463c77b0efe2362286c9e30b6a1434264482f903e20ba462c3db13ce17f44aa88d690db135c43648c3904a27aa460c429117f111c4f548bb8146029c16b48b98e6627c245bc959127624da45ac9ef07b6010416348b383c628bc0f248ad8146029c3f541a5834a068c3e948ab8bf6244c46748a58c161a4a450c961001120860cf8820913f24f449b489d93c600ec06680b89137279c07087e70d751ef604285a68d4f27d4223803281a3133c35387bc819f034406789fe913327d421d818b085d225e22c8a8f0da522560cc81970fa516ce29085b50b65224e25a83a2912327ac0f780eb03d1223e04285a691172804219894b11a91cd639087350df91c0e37d8703086522162b784c50446207a29dc53b13e521fe12482208c37187c30d82d890f712dc1d1418985ae0624437487793ea0e061c088bf13e5) (ReplayFast.packedGroup 6 0x264173452f830a277a1bdcae50a5e19dc4a2837b0bb236da212cae508491846572861088af2b9422b475795ca1d5a1ffcae507fd108e57284228e2f2b9438b445f95ca117a580c5fb0b39241e48382e687c7254c1f189ee872f257449b421593da092410a409393e609fc3288093072d2bfe3f989f08abb1d942ae405d80ba017c0ef4069862e01a41864afd845221fa57bc6e50db52ade3398d8292db3234331867512d926c64588642897b27bc26785e3097a0e621d8c3b113620b9a1e4c42f079213b2409c813156e2bda57dcd490fc2352a57cc54b1911000e4d88002902b10e41b54813902a204c4674af7902a204c46843dd87ba254c4f746ef93e61b5c55b86ee90b321843ac885895eb1b7c3768a008947128c4f840038762000a520ca931541128e52084a28b8b27c441685c495e727cc07b8a3e95e306744ae8ad689f327b409584f895df18342f54aed8c660fe44f389ed13d208a40a04ae995d227ca575c19d076e24d2209c76d08252ba61f98ad687c70f8c4a189e695cf27a4124812909c929b64f185b514da20d2572ccad047232aa1dec3bd1836308a571cd611abe1fcc4f8419d833a2b864ae89f295bf233c55b88d08b93170c2e482fa95bb279c0218235028900be1268221005e06144014adb93c608ac508426f84de09a256cc9e70dc6281256bc9f3088a138a56ac76509612b4e4698a9f11ad2a8e0b8816d13fd2a5e28485b0813f2a4c54b8aa3013d2a4649b8a91125d11d623a8129044129361b78a4c937329bc52689f0801326e40044ab5937e110c36b487f830a21fa3c6c6ff0b591a0e6d08da30ce6360c38d420793ce12e410346818d062794305868115691716397878c840f081c2e2499982f22662568c35313fd2ad62ce85ae949327b411580a90a8116d64f1850f0b6a162a4fbce2d09192666319870c923731fc0fc8c80874b1bfc22c438193e6110c1c083a491d7250c48d475593320d8a3a8c7550ea231fc6408c7718d6292463448e988e215dc21448258eee24c23d1c22b0f33064c11044ef93d6209426b84cf01a2182c34988eb11d213ba381c9e50e06221210bc2170d9d122e24587a288ef122c3cc4425884a11da210c42118750ef61de8c3c8f4727dc3d149f993ee382a240c52f1b3a36da23fc47f128a1204699480588fe34ba37bc47f1a5914be29789f8891336ec244423d81562ad211cc23913ce08f437b89e28cc3198431086e310092ace0da8ab28e431cdc3904a7b82fa29ea52fc475045602a4094887e90e321dc438474582fa1d12479c2f714bd20862398820918327d4330865311811fd63fa89ec912f197428585b08ff7043c3fd464f93e61114327466f8cde27ba26fc18109bd0ebe3eb85d10fc2241a1d4ce271c520ea41d74389871227b2323c64713e10e6647989ee8207225c4f640d793e6035c081839890231fb440846098e7a1822567c86510a92b363bb877505b12b2e4a3829295931cc44a086b4958f042c4ff4ac593ea15dc21546c189761b02561c37513e52b0639889ee957f36e42444abb809e00aa55ac0ad05ad2ace40f85fb11a52abe4f384b314092ab62fb85ea8e8b05e43f2874514f5267e4fa8473085d1ace4cf86b2895b12b41d144df82f6053c32a84de91971cc446547118e221e62555cd211a512aa653b82f113fd2a9e52e8a6f150e2792552c86513e12a8e030806703a92a864f180790c7d2a763bb877513992a6e451895d102d29466d089f91b6a14ba485c90b1c5119ae14e8a510cd522ce45989ea952f01b404481d4952701ac03781d4951f278c2648a6d0b152736334866705b126b6010801f12aa278c4e989e48f6737f47028e210f661cac28089ad0a361a1c4e6860e951329bc428886513e12a1e3b68887109d2a16537841510c227c2541c6ff13c92a064cd86b28b3727b42cd8a7f89062a6436742f19a920bc46a5472190521c8437e4a7b8b8e29e639386fc94ef352c6a482ed14eb197c4f74a599a9229646a54a718c96276a537c7f313e1296e3ba83f88ab71d942ad470593ea10ac52d870487e31cf460d8c2307e227a2535c9ed0df21b843694a6993ca221c2d348bd8c4e22f44974a67910e2996432885a92d7279c0a28a17028522fe29088be8a0f141c32b896a94bf27c43f986a494af04041734a5593d631a433a8a5398e63222384c0870e11294643089ee8ad307bc2b44a4f93c6010411a80b494430e5c06d839e8ffb27d4222818b08591fe63fc87fd05b125ae3fe85290b6104ce099800d055200dc4b54663991e198c6348c72871308745108214870f0e1c1c4830c86ef0ddc046496b85ae15fc01545478a8e25ac17d43af875e27fa526c86510a1292e4f3822d0d7519fe070867e8a0b141416c467f8cfe0b9a523c9f71c11290e373894d0d65290628782fa947f27cc1f5839687630ec448289f28e4701ec3914a3d81ce233a188c313149e0c422aac9ed0c3615521abc357140128e63a1885087571b94289858480f701ec1d54a3793ce0f6c51540039226000c1734a3591a62a2446c4a2d80060c8c1734a2b808204f2514c0f3072d28963a286fc8e8f1d143a34a1d81c608d40e847478e8e0e5a50dc03d05cd13ae4f184bf09d51ba637186e90d75285669a8d531aaa197c6908714852f1b1c108829705f5284605b806b0171283e4fa819f092d)))) (q (q (ReplayFast.packedGroup 6 0x221c26985b3031a10a44f988a3033a1a9c4f58667137e160c5a984d1168e12b236bc437020d1a1e17b86a6808f011c17b89f4808f011c4f983eb13d116d64f6818513a10c8e6cb83231b3109f64a0875b127108960cb86be808f27a402389e4821734d42b288a31bfa04243b68d831272362c4a08da113de348424489db0e2a291c38c8e1f0e3638c424089b71c0a27da084c7e31679011e1e083bf00660e544fa88a3078a067435389eb137e146c266868704fa042c4fa887507820efc085876d04fa1a9c4f586ff033a228c0198395137e146c1db83c3078a24e454d8459151e250405489ef0212011c43288450b6a08945a9468793da08a40c9821d049a221c02445a390e6133c4b244cd8372076c5a940498092168a112c1b90b45042e4f2819d11460f041df8033072a0fbc4fa86a713d626fc28d843f125a04dc1e183c502160f041df827d0d4e27ac49686290c4e0dbc266410b93da08a40c9821d085608941268159087221bc11e826905021f1408584cf117e29ca340cd971b320ca451685628a3706d40e58b52899b228c19783f907fb14241fe445f8e5e2c6a197c7270e821bf2146c7270ad909f64f483c1077e27d419787f316ae0634214823f04fa0f041df832f0fe62d5c3f986a713d627cc0c68429137e228c0ce845f047e199c2c1828d09a2279222fcb5313ca2a644fa88bf14e509f64f689e513e6228c0c683bf07860f040ce8639049205644f5886f137e08f40008269050209f455a86d71202134c34043f186da1d3c69a8565114637f460d8421169a31843a88c7707fe3234651845708fe0fc42668b4b18be184c30b8c890e26327c30884251a5620143018d431a7a2d243b98a150f0a35ec5a787871b1e35dc3948d8b08ee36843d38489148e387c71885350a0225bc28d8687091a38b470d8e0509021c6c4088a9b07f2301c49c845f12823482539c1db039616742d78a7300910a360dc866713e608fc256868105192d5e0c68429088627d24fbce1b13ed07e663f81f919012d56441885a968b2d144e644ad87f212b416c4b5393e6207c36c853b0e76182c17d46bf81c61afa5a8c2f700650cbe54789e4821327bc163813f06a605b44fa82c7065e10ac2148437026e0422572c3990976178a571c0ef02192a3e3b68a668b172a3c2c584c30279089611289ec8e2f1c5c38c4533910e14ca36bc9f30dae0b62563c4b50b091f163e08a730f89089611282450439224e2698892928b1f5c17d45e78fc6220442b410793de25144ff82cf020e0d3213ec28113e600c4546827c866f12442f342ed8d0e146a084c2c705960424563410b93de0efc1db83c3033a0d0c11e833704d2179c167876d0502042c44389ff05da1f123d9c7e311062b3a336c23904521b3a1bdcae30cda2db41bd45598ab21eca4e3c66d16da271a227c559089d1c665718718880319b45b68ae5080113665b6866d09b11e1657187848a632b8c29842f396da0bca38bcb6d0cda1c5a332cb6d0cda199223ecb6d0cda11f2243cae30cda2db4572848688bf2db4571866d08bd18165b686048a7f2db4336853e922b2db4336891488ab2db4336845486f32db41bc436d96da0db22a6c66d0a9911763368b6d08b91d3e336874e801719b40058c5118cd14062ac85008a37156428d4b4f95c635a25a6c66d189d2d2e3368c4c96932b8c6b54b4782f22d163a08a7a846308c40b6814296870fe449c4879968627bc43c82ce968721cc26185849683160c53d48cd90e6233259ec76d167915162a285ac8daf153c30686d6943f223426987ba90f321e450f48f98d3223e259fc86510a12cf643289c4916b27bc1aa88b4884719b45718b6d08461c643a6845e936f156429a89b69677152c6344875841a062c4018458881f0ec41958912850727ac07789eb03de103c43a81e2844f27c4398826705b20dbc113883684cf099c14188d0967327d4019819709212cde07388d3157228f259acc8b18aa185a599c5810d692cc64a1862112612cbe1f186ba945725044f783e3128628ac4f340a1814a028459787eb13e92cbe054820d042627944fa844308522bfc5434b2d910e2cae3b68852899b19b45b686050a9a25ec22a44b1899a12c2594c6f3084921664438858964f221c3b680fa964b0f8c4984b2388761cc446c409d813a0b9a1b4c6ff0ca6209a02ac08700aa295a0f4c369084d03a64f580f703d1025e04d80970289037e07480df0d7d1d3652c8d348ab315643a689f31cf226fc73d45598ab227aa3a6ce79089a39ea331c66d189e1d320fdcc790cc507e60fd81f905cd2c8623986ce93bb045c4f4466d98860634622419593d631ac63b89dc831b06544f6866d031a27aa3eac7d513dd2c7e5238e1e963b1da43b782d89637240446c4b198e261842260c4c1008e279a50fc0470b090c5618a8a1f062d2136223884c962f2db44f28b9713a60de243dc87b16d92be662f8c7315f12c561b7885096271bdc6a047618ec21d9c16c4b1185ae2c3e041830c961b250446c4b0b8cb6197416c4b0993e2175455886ca960f27c44308542960b1bac2414b03819e1312568c473149128a64f987eb04fe28a206ec7eb01b917ae31385ea93bf039c46845cd93da08a44f681930b9925161a78ad0920f0c8c41c89068cef35242e88d4a8bb310946448c9e875f35241d78d4a8133) (q (ReplayFast.packedGroup 6 0x1fac019415b9c4e0ec4714402b805627bc4f3819d0eda2c444ee815b06a62a3c4f2435393c601041aa808d0fba16244eb421f8ca61b94369415b940627920aac46506a608da0a9c3f9139a1bfc22c408d93de0104366402b93ea279c0ce802b13ba1db4588402b89b6110c4f389ef142e0f8c0a9819d043e0bdc4af8235005627ac17c818b13d228c43b6893710ee2c3c3fe89d7011a0624403815b02aa079c0de814492bf278c54789e48057279c11a82f7142e0f8c0ce89e912be06744f389e9046a0bdc50b83e30ed61dc43bc8a87139a0c7c59a808d15a2065c015495f926e24cc43b88af0c520fe418f895f032e275c046802a92bf0bdc3fd89d7011a2b42015c8bb05ae257c01589d902aa06b40a24ad1846a0f8c54389cd166a0d5450b87fb15a222ec59380b6966b0c7c45687eb12be2764593c9e500f62692568c3e312be2a1e1fc85c71269257e1fe89e4843f280c4f2412788860b5c248812682a727d44f3876d033a054c4ee8b1082a727b40c9895f150e27bc4f3804104521aec1e2821f02a627a252bc06900ae295a543c9f513ce0f8c0ce8a8713ba1db44994a8793da064c4af8ad1150e279258dcc3716952c464998ab9125d257e4af89e285eb0bd45884435886e10d2587c0e301e9150611e854094970bfc58746578a16195a26dc4db13e928e66a98b4e90af01045254663868a172226dc9f314e6136a28fc51f09fd1056430841489b7136c42b89f311461db40ce893707c6279c4f78041125e277433149fd8816207a331c7dd0cc60c7c4f78a3913ae27f44f24a398d9a28e41634ae5832e066416b4ab5903e175a316c0a300e5136e4f689e709b604444f444db90ae279c4f684db03260f143164a978086010435a44db93da11cc26d876310c2214226dc9e713e627bc4518857008227b411a819d13d204443b683c5126e136c1f181530d75195e32b89a4912f21cc44b43fd8cd20ff2539c75b10e91a6630589030bf61a6430c4a558a9a317a524c085116528b645980d90ad1198e313866307f1287e2a68616920f365c6cc8329120d281e2908a7293ef34ac69e4907907e241a4e8cd53169e35da4dcc731161926164f38229022225aa4b7c3e113fd151e0fc80050a8d257e54789e48ad7317c2b5411d823a279a2b5cc6914aa31cc59a4271862e0c4c138856a9233327c212470b862e01a4503407581061c2c06c807505cd09de13b830c80ff01fc35e42cf859e27ba134c27704d1240645189a6902b10fc21b842e846f08dc40a42cf859e285c166453f8a7e1842227c7a7148e246422748cd85020c3244bc4cf15c921d6451895d134d215e4f18a8f13c9011e02383eb13d11f5e713840f1c510dde17e83768e8335e46c58d6f0d05011e0238737110e27921e1c8870e6d011e02389e48783183455640478eda0f044f9804713c60f0c0ce8a03116a174c4f3473f85b2132e26983a2891f123c2654337866e0b5a1afc2f706aa02a41a6423b84760d7c40a473790c21d8c42d471985b2149e293889685cb0b9468f46fd8e2a1c621e2c0a9150e27921e0c9f5008e278c1e283c113ca27b40c98a49164d1bce3eb87c48daf195432b82d88d9b27bc1aa82c68d0f1cbc46d466d8b06287a331c583065d176e4f2888d0a5616b2048c891012112e625c85b70435095e39b82568a370b6418785da8463146c118449785ee125a30ec7310ba9042e334810a8a5327b431086ce876f00cc17b8528808f27a402389e712861db41df83b707860f141e0819d130a27cc45189390c4a18741b78a6713c9180e17b89b88ba7228c40b45b3831a067c36745938452166a266ca8d0999011e0238b2713c914a63b683e7910e215a118c4cd0091041e10584c8808f011c1e089f5020e173210bc623085105664328584826f239c46e410793ea0bdc08341218b0616ca085c529152d041e08389f50326062c4f583c1077e05641db83c3078a27a44c289f31022042c3f883f908b21bfc4f2410b951e2792083c9f507820efc214804702b21a1c21581210d9a10e4084844313e60f0c4f5819d12be21c428d84cd0eda2a6c60388110aca174c7088d831ade31a409b8d351cce37f41db83c513d2306c1f289750842198c5a686d70fe22bb41f3866d04fa2d2c10b859313de348445a810718c61b944ed8681170208c43a88c7718aa21ec0de896d18ba17a463f875718e615343af8c890c2e1e0c65286f30a62115c21287870dee34a43018d3d1692354c6bd8b4f1b1e35dc6d284770f4e042c3088b970a7d1b5e54789e485830b0409f46cd877e0f04214844713e91a1e1df83b707860f0431b89e882b305644f445b38e4e22bc39f44ad8e4e1cfa1f8c513119905661db83bf07860f141e0898513e6228c1f683e5031a27d4023819d0b9a0fc4366822904fa08844f78159048a056c437897f09221c1421c86d687e332541e083bf031a35bc02389f50b9a0edc1e183c5130a27cc45183ef1c2225d41f683e51cce067434387f3047e10ac2148439086e04246c186a7118227ac6348c550cce2a644df8583099a146c2e983f10b06221c3f6836f09a616cc25682fa87e32e643f68a9b15da09f42cd88b5020e164c5c082310d0206f463f83f08d0f0f041df804713ea17341db83c3078a261437e89f5077e0f0434346fd93d60bdc4f2866913e6199c2c18b451532) (ReplayFast.packedGroup 6 0x27bc4a88be497d318842b58103090619a45294be7888227fa022c9ef12a22f942fa856b008a14544f54be593de2ac43f8836f0ab618d25f1ca0315622cb2583c9ef110e1d8c07d49fd8d3e244c41480449227062c22384ec91fb14742d882051036207c51a48cf91fa23fc4fe4813888207a2382c4471131066e0cd89ef10c222e4382843b160e20dc12d82970bf2233c40989130ca12f864f5844501ee077a4f0c9eb088a27825b9c6e316161b3a401c18d0316200c0814af596e627aa529c6ed0dbe10cc4a188a3159a24e451a8957132e2bd231bcc5d14a624621ebc3db0c6d08ee1eb823a8bff1bfc2ff4bc382522f0a3afc9f308861d7a5efc9e30dd620cc25c881e824b049416b47d9809e1f625eec36506992f6e3ad8b439282228c5a14aad934217dc55685130dca03e424c81e685231b94367428f85220a3c49b4bd99912115a599c87316652a361f188a3126d1b6636c8a8d00612f5e247841e97ab0fe41e082d897a71fc41fc8bb097a306d42fd84f0979f25043ad8936899b27cc45184cc8ac31fb43f883f90ac11b564f184bb0b6e1b521cac3f91162171c4f286ff07292f363f687f117970fe45a34bc980820d5405c4823904627aa5d9cd8b1a562eca5e3c9e50dfe01225e2c43b085d2f0e2bf87a288f327cc454860d08f12b1e4f18873158d20c63ac89eb0ca620c25e0c3c1159a2c42514cd570f0919d658c867514512efe32f8d20977b05ac4b5485790ae279a59acab1166a0dba560cac10d691e3e398878e91d3083405688e89777279c11a8a3697730c9c1b74ac7958e0dba5dbc9ef10e612d42814bb593da11cc1148540976734f44e8447b8a42148a1fdc47b07f52ec63b18932975f1b9436d43e790ca0f9a5d6c3511325150e1c283830a852d7629285a68b9b2ca45ae84248a8727b411e85cc852f096c14b854291c7238c2654831910e1bfc46184cf1062134426b4bab9b421222297c9ed049214ba332c66509112ea64028d40974f368c2444ba59112002253eca7d0a452e8e2fb88d0974310ec3824047808e00aa512c727144922d64f782a5116913c632988f90cf1121621d842a88b7116c24244cd93e613342784b9f847a2bf25cec0390aed292e2238a4a9737110c59c8492972b2eac2e48ba8872b2794295888d11c61cfa1c6c395071a10a25c9ca61085512b645784ac97230db42f44b8f9aae26fa5b0c2f716c12e3625284a8939f27b408889ce971701041aa80b697132c6430a4b6d9756033c5d44b639162199c2f886070bd52bde3298af696c3110c2144b4982220872518cd1f1691184e62a8c5d0c2628c25a6c9971336157a230c43708c12d2e6c88da482ff30b40bf8c2e9693185432f8a389453315423e8b1916762452503c88310a910f621e843708590486313812107f1128e0e581a10945224e71880039c4e000c714455993f215623afc013001e28a23aeca0713c903760d3801301b91d5e0a68b628e431d74449417d82f205f439041338022003c099447f8eae11fa1ffc3ff08fd14061ff875e88f7140423d445b8a02116a3c2cb490f09289e5a48d7c937f2d246bd442188422d321dec3bd1699115e652845688a330e45a5444d889a27cc4df845113d5162e2c589e286a7289c1a943a5874a27b2591cb6113d9225e44b89ee8a6721ac29948e991d227d2368c6d113d9205640a89f4843f087c4f644b98972278a197c8a7065d12b63f284ac958f2b1c4f1484d909a27aa4a9c95316452ace1ed89ef07ba1cc4281478d8f1a27924ccc14d133129ee0e58ab294bf05e453d4185830a297a575cb6d13d9195e3f88656878322a41e0415587c205521f8c3f113e11d061f18aea8c3f1d7430f456b8cce22a4306853889b313642b546658e8227c2308c6650c21271643089c483a3066403b81d096af2eac5d48b5712a92e1e0738b78950702a454186d2970b1f8417d4b7f8dfe08125bec9e7021e1f7257ec11115f92dee089810f05ad245648a86108e8b1d141fc42cb8596278a5b3c76d125d21e632986da8583077c03381e6857f0afc16042cb90f20b2a57ccc89165113665b38af8884b136421243ab8756278a5bcc9410e6223425bbc86116eb220c42a452f93da08a4297466d8e9219b25b9c447012108764f68229032608725b8c8830e6d1c4e2a686128ccb19942a587129427285c58846b98286284c35c4b6f850201a25a7cd55169d285e4a086270c521d8450b4b6d8dfe087a5b5c28105e92da63f386b886bf11cc1af4b418c522d041fc4b6796ba322252bca57062d2d964eb897e8cc72eac5d4866312a92d8e0bd8a4c96c3194c1d24137934204da5afc8c3114a0bea5aec67518d52d6e45189348cab19543084b5993422d425abc0050b912d460a280e711a11bce39d86f289e307840dc81db09e1016e02d80b6968f1db458846d18dfe1b4257dc9f91c3d0d7e1b2829b06bd107e26a841e8cab287c38943c18caa0f024a2cd491a962bec4a24b4589a2282a59ece1f0912291a59ac1f70b09041e083858494b327a460d897508f928565a78a5914292c9e28485c6961f2a0c5434ad1831e0882543c0a908b128c62b5854b191100ae01583c313c9285e2e3893690a321843b1885092bf27d42218b508a8327b40c9837f06fa150231dc03b0289091e4f582470c75136e651845686a727d41a180ab015a))) (q (ReplayFast.packedGroup 6 0x1fee13f80688fb3279c4f189ef0082284444d44d98e160e6a22ec87b0e7a308c58d8c5f08ba13641e347a59c621c1630789b68d8327a40b28a210fcd1ae64a189308767389c714897707661a02143c8d111b20a1c2f146ab8f9e1b022e6c47d0b991a8e63589148d1f1ae44f344ff8d460342125c24b09fd19ae07c81648c7b368459e461390ee2de22fac9f10fe2212a1adc35b135d17961ba8a3e8aab194c1b487ef13cd05de32189e682eb30b461789e902ee05d22a6c16f009a058229cc749111a1eea212c86315010f1e43d873d18462c6c2f4854d0c26315423e842516762ca215ac18d0326040a022c91b16ad001e003829d0cd627d415a83c706ea01144f942b5800e0a7433582b513ea1fc43f989ef10c21cc44a88be50c6a15ac2fa89fd13d50ad600382b5053a27bc4fa866b0fe21fb430d83ef114e1a7c23889eb13ca1b4439889510cce2f9227dc9ef12a22b02276c44509d912be3ac89c487d327ac07b863c84db1f8c5aa4269831627aa10dc24d0ff505f607b89ea82af1bfc43c4133809e0b6a003c00713e900c64f182351715001e4f2813313c6055c237886514c611c437580071006086c5ef817d13d623cc40885e50d4a13dc13487f106de1e943d485550c3620a4193826d090600c41268be906ef020c5f043639286228c47e417d93c61bac3108a7e82af2794099815713c62194596415782ae0dd44f988770266278c37584b905ee20cc1b1862102f90d8e4f587051286145a19bc5310f0d05f609989e305ee1bac25c815710ee0dd44f988650ad61bfc419881f0db619a44a184fb159a05f20abc13313c6200c37584b912862e840ab88331146145a0abc6210dd61a7c0ab89eb0dfe219444386db153a214a0abc9f317dd04ce09983750b8227ca099c13313d6170434f413393ca221c37f813308de11c407d89a50206199c56641338d1e04cc1ba8383070a27cc231856b01f62fb40ab885482671a3c00381330fe600cc22185c113e504ce099880317420fbc4a186210dfe1a3c17b87d906be269408184830066229c33386ed0dbe11344388a53159a20345f988fd08be1c9c407885d12b6255c4e68433140212bc3558362826703ec42a813302af228c3ba8777103104ce1f7862113e61d7c221837707d203e449487750eee2734368853917862b340ab831f02660cda355c6ab05f5118e1b282f7121508ee231823a944b17d445488d0934b1bfc4d2468f93ea1a3c2378b0713c923b61448a7d11d91a3e3478b0713c91a3e4fa89e50d1e0dd44f98045144a211c5f54a2593de2184443885a9007064c401468f93ea27942e0868e808b27bc4a888610e6218d43f8882900891a3e17b836513de2544430873107de27cc328809304fe110c512870b009a1a3a512c7e316e12696334810291fb17e448185d691ef094440948e5848a23da40cc9e50dfe15ac16c89cd0a4a269440c88fc89f720cc27d8516808b1fcc4f787310089229e45389f491af2f9414b48a793e61d7c5cd470d914e28920bec5d70bea17e44f186eb097229b428b82fb087605f428a89eb07fa186c16c84d30e19232e47289ee919327bc43988cb13dd206e40d88c88a2f207c46b845f0a2d272e4e582d8800f001c4fa4bf3959a174a04fc569013e0b9a281c873097e140a5f8c6eb0db52fa609282d7009e13920bac17505cd1d9607f87649533031406582e68ecb0354202463593de1d9431a4967910e2c7407d491385ce0b7402682da921722ec1aa834c8e33125438c4125825a0492445c96713dd1fee07c815c8d5f1b8c35746a1832e1fea003c00713c9024e4f9844301251a3e35089ee8d1b1a343478a9913d51a8616d87590fa21b1a242c90b1c4d066e0cc8070800f066c24280070fe6221c4f1886510a9121617b8007910e066c4f188b9000e086c5ef8a6308de12144f58913087628d44548acf01f61fc458e44858336278c00384710dd61bfc3108482843711bc53184710dd6221c34f8acf13d61fb43f886ff0c36120a003c19b11722fc44f98bdf000e27ac353844710ee226451a400783362fc44f98bdf13c61bac25c883311721bfc2b5848510ee28d44cb899b09f60ff4350887d11122b3410d82fb0bf2001c44546a19172278c432856b17be28d427d83fd101912160cd8bf113e61bfc5ef89e30dd622e45f48485114628d2003c6a1000d086e4f186eb04352fc61ba84430065086e0be861b05b212cc386859904352036566885a89f7278c432836f101a13ea5f7c37512bd13ee25984fa97d306340c986d297c727341d2409f80f2027a0cdcbe903362f8c17b846f117221dc1ba89f3008a221c5f5c9ef0e6d2fa60cd838517c602cc45d846f05620d543ec84a506ca0d322e0c76d1535066e5f1846f11720bdc4af86a713e627ac0cd856b17d6066c3f887ed0c362f8c424846f05ee1a9c4f5895f13e615ac1b784af108a1bfc01988b906be200c24184850dda1b7c43885d3146a256c40f8433117e17042d6419b97c611bc1f7819b17c611bc17b86a713d61bfc4af89f311720d7c5f7887d11122fa25f7cbe305ee11bc1af86a713d6257c4f9856b0dfe22e4081866914a5066e4f7895117de064c3b1819a97df2fbc423880303352fbe4f7886105ee1a9c4f586ff0206157442d4a538c422b342e9848310b6256c42e8a5297db1fc456680fa97d7) (q (ReplayFast.packedGroup 6 0x2ca61fc8b06962b0f8c4a1855295170f8c50482c691ab236454588d4960f1d8c4a089149603189c1e04af783be079c03387e6918b0f74462882f13dd2bd64d0845f1602175a1e3c975078d2b964ae8b668e4318845f843ab8c521c820fbc9e310ca1b941d581570cae07dc31388fc896b12d45644ae38eda294a568c7770745156624585588cf72a7c33d47a58ade131411182fa86ef0ddc4f547338e6627ca117c22f04410aae70f87ab0f4909563dd82ab0f85090e12a82430ba92af64f2888d0ac11f7623989ed0dca2c2c590419192ba27cc4f4827b03211a4e3ee89e6882b0dbc20a452d888614b232ccae5070600ca129c69304a61962281c9e5110e15ba27dc50313dd029625b84fa806f029401b8800943327a40b28a1902cd23a64f68621157a1dd43bb88e88d5f11cc4f686210dfe1aba55ec62112292ab6319854f12691abe32986ae951b279429588830dfe16b24d9c19313651b6636c89f286d708bc1b54a7f831a12a253cc09901da0b9a525c9e7022a2eea51fc5c704f9188e4fa862311d928ee00287e6945b08a456843e587ca0fb44ff49d98f9e135a4e0c7790eb226964f783db0082038234ec7cf0d39261e4f788611581260e4f1822b0175078e042852b03c524ae00383d713cd1dae4ae892e895b1dac25648ed93ea2e4c21746ef889a110c377464193ce186c320479984521e62134c26915e9112e22582f491bb27d41ba846f12bd233626a898688db11b4466474985021d2418a48d7898227ba466c367084d229e21f8be6913f111c1384421884230b41de89fb180e301451d8c2e882f278c02184168833278c02184189117196c556428784220a1a43ac8d713e113e627c89ee872b22bc1ca4843945a27aa315ca5b0c55155637f85548b9b17341e344638536118a407c88b130520361fc880c8bdb05ec2f6445d93b2278a22ac45508b9200600888a68cfb115433e428f851e2f4a38fcb3313dd19b60f08bd083df1bac0f744ff829a19b215ec2bd09fd15362a689e88bcb17944f946ab8d5627ba35ec28511d917fe4d289ec895f1f8c257458b9792278a2b0c5ff13c90a4614889ec87af0a741eb454387b62a32293cb8b13c5128e5b089f4887b298c2a143b98dfe2bda1c5c43d13e90e1e0ed84a281eb0dfc0d180f4868328fc4f642b794fe27b2159c2b31255042e3f4810a85431fa429340dd801e0372030c01d003205d2029c023003e05d2012c34906820d1c4f482b7077227bc15382a113ea2004223842f004a27c41dc89ef054e0d1c1a082a1100221dc4fa844700a60ce43bc88750ef20adc1a383b913de0a9c1a082a1100221dc0298b3113ce27c44fa8447085e27a419c833306920f8c030805307c61de41a383b913de0a9c1a082a1100221dc59889e713e227a4199810913c601042c540618ac221dc598831f01061af452582810c562d9c57089e913ce111c03080d90fce0e1c1c5871f13ca03dc4f387e70b22120c11c81c71086203a2b0c7eb13e625742b089e5151e278c020858a90eb24dc498895d0c52189c4f9836f0fd60c7c0418121119a18aa012c2150282009404181c30d791f7602087dc908700fc09d471f93d204444e0462b8c520fe4313836f14f1164612686ff03bd162e4f189e716fa162416b43b993ca014c3bc8875077113e64a088a313e221841b787311372240c14b44eb908609bc46e44e392ae227a264c4c90472162a1dcc2b700a627a41a3834106921de44f983b9089627d42148877128224c431584f88797252c16b43b9868e0adc1a487790682014c4f989e9042a112c2148877128224c43138629034a27c215bc18b13e906961b783c2832306744ae89f30896138a03ac043016d014e4f4834706920adc15c8191054a27bc15c82b706720d1c1a0834913ea200422381a507960ee42bb842f01061af403a807b05f2071c0e184eb00a501d604186bd00f627d4223842f087627a417c81c313e220dc27585910fc601d20c8c9ed03221c7a55dc95d04f9034e4ae8bda811f111c4fa402581a60094047413b8276279a54ac18d087610aa518ca3113dd265e4f6862116e523a65b989ec8c631a0c244462f932e266c50045858c5e18c42c2409982ca00a404c46079286145a2dac9ed0c362dca055c0ab11d107be11c85b4821b07bc0b5810c8ae715cc26245ed8c0e17b2336c95d0cd92a463f18b70848f27ac0c58246950327b43728b0b0d9d09ce13989f294fb25744518a9080530594014815c94a7221c07d4a3f89062a5422c4915922a24ca10dc21b146728cc0af4a09928625044f3804113dd215e4f383db10ad276645d89d905ad258e37f8963174927f64f987eb04e709cc574469192ba1db4548426f93c621ac348426b84d609ba33ec45d1231193604284990cf219f445942cb8c9a0b2a4e2c88701f627c24dbc3f9052126be51082e689b327cc13a84d892db039c2fe814287df27b436e86f90da5074e4f4811507de153204fc2350ad2027c07281d289db13b44fa492993de1cc410cc9ef12820862067c0cf1415245655e8930897b27bc3ac84bc80db04444f4406180da01841894063810e018c18948fd959a2c52453c123157521e662e819518f225b2425c763141120ce4f1851310ca1322414c8810eda1d243dd48198472063410186ce901f0b9c2b48ae2901b160c39f480386ca) (ReplayFast.packedGroup 6 0x1014530839c9807001c15989e68013256c00446758cea278a2a9c9e7022a0f6c2a94a759c4e243c714484187b621023fdc4430ff519de33b8a74980328a43a6878491af2e4450f487f971e26fc3a6c74d1a791ea63cd8d4a806f00dc16b47a194de14b2304c6e50b65130e3d487a10d8d114626188d685d718242288c1b0bd1057e0e281cd016d015e091822b10fd012e02b804b05d620240af46e984721ba41f18b5882bb05744f44be18b8616b202cc05917c12ffe4f280b7018216f42a24511887610ba250c903103e128428886a48d0f0bec40f868697fb2c640ba8a1e97f7152c55d4bf993ca2e5c4e9860496b72c6c4bd836c90bf21f442f885a8a5f287c4bd861686430444297409590ae025451b431b8fce0c6c1908aa2969f34d40ba83af0d97184437e46a593e2268436540a5814a27ba300c6eb0c0109861b786a484b309641308b0896771cc443086c6957731a450f405f93d631ac2a58c7317b1016e02f805a86db0db42288c1b172129e66038b908e7b1cf452a8b4f180926663a7899887ff002c43d8751032a0ffa179cbf305e526fe6ac89be944f356451347859ab21e12402cd57144d12464028490938f20146a146f78dee124222bcc8b08ad246664589188843108463043bd877a318243dc3bd18c5002e1de800a8c2f271c30b473d938e317a304c87b0c111afe43d873c86db0db43044177825a044c0bb465994f227a210ac21513d9173632c89f488ab11542e640db81b627aa291c52313e1046e08d86be951725745ad48f787ee23da521c9411515233e17b88ce933b2674521429f91462aea01bc29f006d17b60c085ec8a8b15144f247e589aa093426245af849a02142d745b18a4a19a42d84187830e2cea27fc14f09fd1af635e89ea8e1b1f943864bf791061fe442d4bf58eb221841b7854896531f9c0b049998ea226621ffc4db07fd266659483fe8ee31dc44cc4bf386da1cf25f8c5c70c852666269899897df27ac635854b121919b6314866c8d831bfc10f410f959a24e2079c9f3064e03cc087837f0b0628cc36042c581ae1d941624a1d847208b436744f593da08a427a47d592ba240233ac22d0a4d10d621f843488fb11f433a40bb8c7e1f5405d421b93d2093407c821a8d47065c50e46758cea1a8a5f6c44115451a3e56e8ab30d1d1a0e38e868297d70934124810296ff21dc5b04af193ca2dfa161c2c30865187657889e881b727a4124819f0252036a291c9a10c390a2645c873111690a1614282890a45085e10b89f48df3194c36e86f8918727ac32986ff11852d3e4ba89e8942b285451c4aa591de0a5a4cfc76d14de2a9442d449793ea0bdc4cf4017802e003c00989f50aee125a38aca39169e1d3438a46d584a21b5213cc9f304f22ba25d2c9ed139a1b42420c2a508de0f4235fc3850d7d163611a858c8c8317dc42044b793ce05e40a68951096e190206dc9e913d627cc1f580da8d531aa40fa89ea946706741f58b10860f0c1c215415d94660572400c37512610aae52382aa872f1db41cb42af85ae0abc01a880095932b244f74b7186de216a4d9c9b313d9063e0c78070966727bc02083db06aa0a940704b2990f2136a526c9e902222dc210ac123042929165d289f290271f8c4f8477d82f2053459947738156221c4f246f18c522932370c8510fe21fb459446d587ee204a0f2c9eb01020c4c0f246ab96e227a201fc03f13cd1a8637086f11401124e4f188730e6220d436a88ef05f5004600b801113ea0df424943a18e160e8206dc9e913e6193c56b80db14f119ee1bf86a08cdb195c43288fc89231dcc3be874d1a8109de16b849104ed17a643d85e88aa31b9428989a10cd90af60c68a450da503463e687cb057a154406844bb8d561f3c25d867a97d3067c3694a658fc6299218bc0d501fa0c5a0d7c1af035604ea5f3cc2316352d764f28b5d05b12f7e498891507012b8613a8ae091ef11a447b415982b2278a24bc9f508de1ffc24b4acb93de12fc5654bdb93da1bfc369475f93e60fcc3af45e790ca179a486cc7719192426484890d14012f4e2e386b897a3279444380aa8627019c04483128df31be436d4bc982d61c2a055c0ab13c602a44f28ae313e12bfe1b182fa953b21944f8420d8a26163a055cbd3153a279457f8bc9041a27d4055844d088e27ac37f8bd097a727c457189e495ff27d417b89f115fe219442a4bc9979227c25e8c8a312ba08c25e4ca9d17362792106ca9d042608345e489f506ea2cc25e4c9e5173627c254ec9f30142278c109820d153a2cc64fa84a3088627c4214886515fe215254ec9f3179227d2390cb31153a1c825e4c37f06fa279411e8ae313e10ff63f883fc978716e450543c7983627a44f38c07078d2eee07d88650eee0dbc42a48cf95fe233a5d2c81f0db12e6e4ae8bcd151d2e4e4ae876d126d2e3632b8b0115992b3e3b18900919f2b3c4f842c3858616fc46742db86ca0b6a5c5c76316852dce4f284c50b5602142c8452d8a5a27d2396c8a3103e0bec3968b0c922704144894b7181d605ac50c4b61892e27d24ecc4d113b105a6026816f02d129e64f580f7005227845f0806714f100fe01f816f0d7528d659b8a3511b20f8c09d4b55819a02d259ecb8d13e92cee078886e922f223448b4b2590ee0eec59249858046007c4f380e50fce2612599c3f915c9))))) (q (q (q (ReplayFast.packedGroup 6 0x123c60687b716bd059e3c8879f162103fe07f84d113c9048628585870932292207fc9f1134203fc26a812113ce1b8c2fe86210b8228144f981eb082e0da44f5844502ce171c3218ae706ea16d41808af282cf1b8c32e850b0b0e1934413412193ca278c07f89ef008227c409081670eda2b8c269895d102217041aa82f70a862c2c26389eb088e0094046851917960fe408a8a1d0fee1f6444d833f03c9146645c88a3008226843f885870a3a167c40f82411469131e32b8bd482cf04844f180ff13de01044f889f308862b8c2698355096e0bdc29e89eb02ce278c26a89f115c6048407f89f3088627bc25b82f70a7a27ac0128807063e161c3f58085127a070445941678b8e059c53f88ed115a057a0b3c9ef096e190c4f184d513d6009440380f705ee0d543b684430082131c08b83f90c56000439382810f6224dc1f180e102ce093440e82410dd2283428c87d88a7b278c4f78ae306aa134c3b680410ca6195c37f855506d2171c12084a10c560a043d8893707c628ac35d8a0d0a320724293451986920cfc52b82c88943194c4f186ff0482134c32b85c70aaa2b8c3688a870bba19d40e48a2a84371db43dc87b517962f3452f412193e226844f182a10fc60484451821b15ca2b8c1c682890bee1284469421b94b61d12090c9f10fc60a844f180ff13de010426a89f30eda2b8c26984ad071a048425b8b0b0b8e17dc4d88c0d0bd6287451983e3043604ec1a08a87039219d21dfc9ef077e24aa029c05316ad0f364a188e8877f04541e683bf134a2ca2050c0a10fbd14461ba83d6882f07ac5eb8416898f1fdc08e892e896f0fac24f416788860ddc0b3449f86ea087a247c1fd1049107e0638a8c81ff03fc4f989f1102217d41cd44198bd229521cdc95d17150e4653c8a1e841b02142a240ff841a27c407f89410ec6110c1c885f51426165c2e387b10c550e463b181fd138624c443b8a6081ff27c410687a110a1035607f80d507350e3e25b85c70a160e3c41684f0871f142c3f48646871b12b44e5421f822a2102106c9f11282128c43b875b05ee14b449b84430a22184c2fb87b70f3e21843c781eb16bd081e26981a48403232c35a841f091e10620aecb650fd5047626a819d02b9023e04789e509a60376092836f151d01fe06e89f102b2023c17b807f0eb6047410f81930401047617b86e513d6181c5bf84c7023a23b203fc0dd05ee05644f889ef00fe06342968b9b13c90806251852d11da21dc08ec43b120223844dc407f811e1b94369819302b2110c06e82f70dca023c36989f10a7a022c26a84a3092e00441c6887707220e3c21d823d040e1544088820d13ca1d7426885a1103e0bec0ae8519000a117c39782010fce0f8c59b811d093e01fc3f5453d8dca023c3698159088627c428984d513d603dc303824903ce077c16089e5010a2684609849913ce17ec08885450a7a28ec2ce464b93ce301432588d6841b04244f840dd93e2023c10689e48117022c06e4253889a094a320c8a90c812d7e1b7873684b3096440f4b5b849208b43b9819f04410836092820c82c7135407c816289cb0bec5af84e514f52bde38a8d7691fb308c5ad487f8222045c1a0467998d621fc4f54607831a2fa22d0c8a30c0d05660ac89f10b42195c4f245a193e20564329808f175e0fe43f68a8f13c905660ac81fd011e04943b689f110ca0dbc2a489e482b31b9404785a113ea19e40f589eb13e2144c0ac8a0510420d02362c473090519e64f9808f0dca1b6c585881113e116862d0888713c916864f8886516551666310834089cb1134288420d977621942cc85a1041a161c0f588fc824b196c3138bae811f1354126808f031a194c4f586790d8a27d407b84e515ee000424d812495ef2c2c26989e48d8b27cc04789f113ca134c4088b0a8cf3023c329867913d603dc12686c50cba196c26a8af68cf327cc04786c50cba196c2c1867895ef160c34a8a3302b9059e4f582d716f603c457b8166983f28e451348d5920623522cbc9410b8e24c2103c5510a261b944f38621040e165a609c9a10a2627ac2fe84990316278234ac9e7128617f432189b1115e1a524decba91379163e694858e9397134c38c487f94aa304a3eeca550e251a564f3861b13951a1e25687188cf32574588466181ee0fcc0ae45a593ae03822cbc9a1114617f44a186790d361a1a2c7c9c710fd100e64a8682811f1db44f8840313ce0934372851310ca188429489e50b2e1bfc2d2858f13d61a5407d885b011e1fb41b789f50fba1984507887711152e8e4ae88bc936f26843f8836f0b8e2e8a34aca6f10b5100e4f8886513ca165c37f85a50b3e1a544f5840313ea1db4432885310b620843f689b6898301042608158983b17ec5694c198dfe0b0260bc0a700592bce3b6881114be27cc140837515e51ace37386b2982b21dc1dd89bf87c617722c7c6eb0966163a32ac9eb18d6152c32a49bd971e26f44df46378a9618da609cc730d07152c2ec43af8dfa20fc1d742ab8e3a1a0c6d3848908ee0aaa2accda71b4212042448558982319cc6c18d8a905325744144c0f910e2792501ca0313c92b064f1863f017e02ec0218ac0935b26b40ba4c0d8c4e24c2106c6e504192bbe16c83f915dd08be233822e981726844f84c09917600b230acd2b0c2929863f984288d071a0c4f8439d93e6) (q (ReplayFast.packedGroup 6 0x278c079855513ea076c22389e7071a06944f2438d93e60fcc13f80f70a9a0e745e4838c87471c3c1b280fa83af22bc0eb41db93e227940ed8ae2852b27cc0768097073907de4fa89f30886023413f83f30ec62504398885101f61fb44db870f07f220945ef887701da1c2c32841db93ea02344f589e5052a195c0ed835f13de1d8c43089410e62130c50941db83b602344fa89e513d6195c329829503ee1d7c36883f90002118c1f0429593d627944f881258dfe194c4f18baf0c52049437289a110ca144c2a8836f0a1a041c14a82fa83ef27c40fb8ae313c907de4f389e513d61bfc32981db13e627d404681f704821fbc221836505ee2624232847308d226d43fd831b01e6189c4f8838d93ce195c4d0876d05b2171c393850b0082010c504898683ef27d44f889e303ee11cc57543398dfe0ee4092866c84af27ac4f183b90c521bfc09286e50ca6195c419836f10ca296c1fc854f0b6e216c12b88f90b2a208a147c729051e363a155cd830f16363c6b7858e851f20143a68a2683b727c44f281a513d503ce3148b2281bb2504100408d811a023c079408d93e227944fa80dd011a03cc5cd89e713c6208457189f0839b0bdc57189f081e702344fa80f308e6279457189f081e703744fa808d033e111c07989e3039a279c06e808d17a22bf20e6c9f511e610a443b864281e7037404689e513e627d40cf80a113ce27cc4fa819f002203dc12484470eda0da41bb81230c4227cc3218a3310ee288432c408f9146190a046c9f101ba27d40468643114627cc19c88770c421b8c22381cd031a120c126808f13c20704216408f95c62792046c9f1011e02345cd89e4811f27c4047808d0a2603744f980f70dca279c4fa844713ca1b043098a8f0fe22f341b78b35061e18241a0824d06ee19243f580f3032216d2047c08d13ea03744f980f7088e023a046c9f113c6076c4f3864713ca03744d08a7313de01041aa88a312ba1db40128887168e2f343be8b931022150c5218b0b07f20b2445c808d0a3a1bcc53d8b8509ad076e4f389f501ba279414781db180e0bac4f38975192a0e34155428f93de25043ad89f113e603dc22383e10bea0f0c1478341146617742cb824d0dfe21dc1878a2103221ffc32c837716f50aae60d85e90cf1076e6c18d6f192a301c4f3897513ea03744f2841909b627ec00582eb10f61d4423f84910a62167c6c7878b172e27c44f980f71cce38e43b68887071a076c69089410e6217d41d183c283b731ac60d8d6f13e2384c5c189e31bfa111c69a8d831a5234f40ed8d770e52362c23b82ab031607c41d98e271c5225dc0ad8911172a104436543b38f4e1c147188e1f148e12246d08d971b320c8c41c883f0cc62d3a155cd831b1635bc4f88e1313e637f438d82ab076615621d1c7ed136e0fe42698825074621dc3c0886c83b72e0c4f184991472076c308438d93ea037432389e313ca221c4f884170eda279c02089a113e60bdc22386530dfe195c26386d107de09041c686270c520fe4505888f14d2171c1b787270e6a1a243158549146a2284140885d12120c342e4833f0b1510664fd82eb10f607ec60d84188c8f279457189f0898f131c31386d08c27196c31382908c0f2b8c4f245b58d821b943b68a670fe21fb41fc85b306822a04126830f09360b5a047c9e50dca1db4443808f14ce1fc43f683f90b662a045b985750745069658088a30efa0692263cbf50c521b4206ec0dd13d627c445188110efa131c4f244a185222cfc314836e81bb03744f5836913c90ce632981cd8dc614a206ec1cd13d627c44f286ff077218a406e41cd839a27bc4f58339128217744fa85b505ee2794591847310e107364f189e70b6a27ac3298339161e27d44f9844313ca287429381cd13d6194c36841cd93ea064c0e6849686730ce41f0c9ef12821d6c4f886290c4e0dbc2fa820109421e5450b43398c5227c4313836f13c6279c02085b506aa045c4fa82f713e6110c4f586531342279437f8657078609041fc85c709420e34393850b050229a4042898f061a0d9c19c833f0fb228441f0831a8bd708043cd80fa8b6b27c457189e48b3f34d45d48208882b27bc3148627082914f62a68741007d146637f8b5c8a172cbc5a844a18c4e2d0224ccd2b1a7a2852247cbbf0e2d09de0428276863b227c18e831a83b7076c22786628057279c0b7854d007e00ac1f188b916b111ee64086a918fd113e01180210ced07860d081b51289076e0ed81e11289104600c801b0ced08265c78bbf0b1d081e07f89f484032cec4f741a58cae204416c40ff81fe062c0d289ea835706cc0d58410834b06944f3836913c906be434899c834b03fc0c581a4811b2b8c268895d0eda150c4088a731796146404641a593e227ac0d28b0101fe278c100895d0eda150c2e08041035d08064f78207040107fe10481ff0d6d10967138e29090a2724487897c84fb1a6c23d41e5957e399c22741a593e2069407f81e5031627aa0d2c9ef128221843b18731130e1b1c0f58201034a22c40d2879f0c4e09f2100c9ef0ec625044c381eb0e622184363879f0f3a08044588b5e840327bc3b18941130e07ac3988861102e08020f2c1e513ca134c32b85c683cb27cc21284b703ca27941c6c4b705ee110c250853d0c4e0e32212cae313c9105e373893f084907964a0876d179e) (ReplayFast.packedGroup 6 0x9dc04081a701e2067c05040f193ca27bc4fa81af13d6020413b813713e627d4221802b01e2081c4f288870dfe27d44f9852d0352110c045876d13de2504605856f13e2074c43087311196178c18788ab079506be11789f0834f04dc4f1827713ea27cc22180f193de03c4019413793ca09dc4f38081110e02ac57e89e513ea07344f2827713ce00ac09b83d713d61bfc329876d110e27d40d2895d0f761cec3df825713ce279409b81f70e8609dc015876d010204a44fa81a507ae0f6c4ae81a713d6258c37f8653110e1efc0d7883109de1dec3bf88d4834f221c0558203034e06a424e8a9d0fb1095e214844d114a1e920fbc9f504ee00ac1eb876d110e06944ae87bb0e76228c59689f11342095c1448a7b03ed04de4fa89e504ee02044f78137141e08bc4f8413793de04dc43089f0826f2794461876d026e27c2082c9f1020a20ca13bc081005611c44fa40c390162f92001c3a90186000a119c9e702da08cc5a8427192aa0eb45b6424b84a211b20acc159040d09062428a750816109210fc6ff0aa21d7444b410785ce09d41d0408193e2041c10f802b13ea02044f28241039a00ac4fa83750d4d0906371846f14a61da43b78b0b0c421b3a117c2f70fe6216210fc9e513d60204371865317b5076e4f788610979041e04085c113e502064f8802b13ce02044fa810707d6127c57189e4820f27d44f7810705ee2a12083c081020e27d40158375088600ca083c9f113ea00ac4f7810713c9074e4f785f513e21cc44d088611282171c4db8aa48347121453a855e810327c44f28ae313ce00ac040828913e626840ed81a3054a228c53d81d3022a0f6c4ae89f506aa069402089e5110e087c44389a10eb21efc46387cb035e1c0a10fc2c9043e1db426b421f93ce0104174816b027d07de44389eb0dfe1e943b684d683b700ac4f289f508de2b8a0e9c0810346279401589f503a624ac1c1838508c62b8a0e9c9f5005627942378ae2834b01fc10341a393de27944f9881110c2221c3ac885b0fe20e6a09bc13713dd041e237875914a502364f78415053d0206015808113e627d41ba8443011a0fac4f189e515d627ac07b8a2111e6068c0c688c10b320f3c08341a38dca14a2083c24d0cb1023604089e7020e27bc4fa802b13e60dd41f5821f011a196c32e89e512ce27c2046c9f513c602044f3810713de00ac4f9837507d6087c309808d094227c2083c9e301021d6401589f313ca237427e408193ea170401581a313e22044083860713ce27ac4f889e30dca27bc28984c100560f6c4ae88a313c600ac237807f002e27bc152844713e2268404088f30dca144c4198613011a27944438a8f0f760dbc59a82810e760c3c304859d085229ec1c188b905ea0cb4163410793c61b9432982b70aa2278c43286e50a26041c4d088330c26228c1fc8923166a092c22f82fa8347278c372886b13e220cc2898107020b278c4f8851310d60414291825f103d02060158081000e27c2040c08113e904164f189f107e2144c3208ac681e329bc1f840818056278c04689e70102278c372865317b62792040c02b13d6074c223811513c61b9430189e50102278c451802b0dca248c07889f081030d042d9824d079210ec27589ef053a0f6c04083a313e102363ba8777011902064f789eb0d56111c040827113e20b9c16e851301fa0b2a078c9e310ca20cc41a85b7103e2bd2046c92d16160a42015c9f5011a03c4082816900560da44f241698ebe27cc4f5869f0492067c1be898106ee0b5a082c08f005503c6015808d13ea03c44f9816913d61a7c07b88771286188408241698056194c3718528820b20945ef8775132d03c61e6802b805627c206ccd83051d00ae0ed808d13ea04140158249033e03c44f3802b03b627d44f280d910422b8a078c9f30d3e0ddc4c087ea81b327945cd89e2805727944fa81cd13ca27d40ed844713ce02340b480d913ca00ac57140d993e61a7c3af827f06fa2b8c1b282b305e900ae4f388a30056045c572402b805619744518ae510220fe2015c16913ce228c04682b306ca27d40ed8447034a228c57281db13ea111c082808d06ca068c04080f1064e05a44f389e503ee27bc02088a30c520dbc1178587010a03642c887e7048225ac01587da845f0c9c314836f159a0cbc1fc41a5834a2b941fc862b00022daa0fbc4171342228c3b18acf128226e458384e3181a256c46f88ff0c5218ac1b7865d10be1fd450041dd8fda20320d2c31f04ee161a0b4c9e503b602344fa89e302d227945cd89e282d327cc34f875f01ee0df42da408181020c4c459410593ca076c4f3808d13ea15540d2812516b62084082841b05fa0bfc537885113de061c01b410593ca076c4f381a513ea0234092882106721bfc329824104921dcc2aa8657088e04144f2808d02d22e341d14169871a27d40d2808d03b6279c4f28555024a2d6c235819f0ee6092411786ff0ca609044108657088e228c20b8b8d01f62934444887d03ba0a0431586f91782245429e843312ae1b241388697076504164f9869f0ebe0fcc13f80f706fa05a41ce81f713de010401b82951322020c173810506210ece4d4883d0ea9077618a830d00d2077418d8a18871b27940ed89e7034a27d409288210dc227ba0d2c9e513ea073404689e50cae194c3688a5b0746189c5ed82390d82))) (q (ReplayFast.packedGroup 6 0x20402c81170c4218a41fc8a5b0b8e1c9c52f82810e8e10141bf87eb094a01f41d88b3711b20f8c0708b6880b327cc01b809900ae001c050802b13ea010414d89e5104202044f88a91056601fc3ff80f7088a0d541f98341049a198404e80a1005627d402b8037008202644f2882106821bfc12689f1054227cc07b83550eea1ddc5668b0b064e287402c409d962203cc43b8273013a193a079c9f307e62c4449883e301c20b2404e82d10809037e01589f10542015c05082b313ea01fc3ff89f301ee111441089a1014622b445d89fd16f60204574832701ea037c14080e705ce036c1a0862907f2171c24a872714be247c46840db849a306204cc9eb13ca1bfc015852b006e220c4f882a1000e086c2d34037805627c44f98057000e27d405084ad01b620844f282a107f203cc04c876d006d02664f789410eb624c41fa859710ee2b5c1878341049a042a01bc037014227d406d89f300ae19ec0c58099014e22b459e409981b600ac4fa818b13e212b44f282a100ae028441080f307f227cc07b8445006206fc0f3824d068100de00389f1005612b44f282a107f227cc51989f501b603fc02b804101420d5407980f7088a20841a38341049a00dc1be841d182a0b044f082c50132126c5bd403793e2001c20b802b095a279415083f9162225644b089f500ae028406d882106821bec4f980f7049a04743f1854910ba280451980ff00820d54079888d088a268430e864f144200dc48781210b8e0c3c08541218bba0f8c52185cf1172027440c8a3482170c2c13d87ff07d103fe1fc888d12821d6c498859710ee22c4269880d0f0200da079c02b095a0a841fc89f500ae02844108b2281b727c40158007095a27ac4f282a10dfe14ac44683f901b6279402b89eb0ca627c40158007095a0a841fc8a1d01421bfc54389f506aa0104293815f0366072407f84730d5e03cc09d85c7137d03fe4f989f501420bdc47640db93de1d6c2cb84d30b4d02ce298878880ff27cc1be827880af001c4f3805710ee190a02bc9e7000e250c3108a8b13ce001c31089f5014201fc4d880b313ce01fc31086e313ea02843298b2113ce02844f9862113ea1b8c3298a83088a00cc182830300ae0ada059c0b30cba160c588861d13e603dc222818d00561b8c06d84730906093418581de81b706345b040b393e6279c31086e313ea02840c587fd0382278412486ce814b0d6c1aa80a480ff001c01589eb13e201fc085869480ff279c371862113d6194c4fa80a11642279c37180070c4227ac32189f11342250c2fe820f005601fc1c789ee80ff279c37180a10ca62a0c4a185fd0c42083c56c802b13ea0d544d086530086057c0d5830700fe13c4397882d0d4901fe02184e70acd001e050800708de27d2003c02b13e2001c54889e4800f27c406d80ff000e279c0508c03056201fc4f788b506aa0f6c02080b313ea0b241c285770ffe129445d807d069a0b541df40ff81fe27d2087c69d0c8903fe06d837513e600ac0ac882881b7279401580db152227c206dc9e5014200ac4f789f1134224ac07f828901b627cc0ac84ff12ba1a1c29c85f712422b7a07fc0a100fe03fc0c68b6081ff279c050807f0dc618840c286ce81b712dc4fa407f814201fc23789f480ff00ac4f589f100fe27944fa80db152227ba06dc9e5000e279c015851102b2036a03fc02b13d627d44f2888d01fe01fc2b040ff805627ac4f889f513ca223415086ff0a56268432980a113e6048414484b713de25043ad821f040e16a407f810f13d6279437f8653005617ec35e839511b5043e274810f0b7e09f422689bb135603e42f282810f86095427985e10d6504864f289eb13ce1b8c310815681ff088c07f410f93de27ac4f2852b111a16ec1b884e901ff1ce41cc407f80fe03fa04ec9e5110604742b082c1013a079a082c271074e255202ec6ff0205016e2428a7506ae0ea202cc9eb13e61114330804f020a017402d8059016d04164f987eb04f20b5a06dc8830ac10286015841313e102061f9804d0a9a1984126887e806f25a43e182810c3900ae01580a1006e0dd44fa403793ea036c01b8081014200ac1c183850afe27ac531824902521e8a06dc0a113ea036c2fe89e30dca00dc4f584470102067c12489f310ee27c44d0881110ca144c3008b0b0242186c44582d88157221c05540db93ce27d401b89eb01020924050802b14c604a44f2888701561e6201bc9f30b82020401589e7025202844fa8a6313e606944f286ff01b6041442b81730d32043c040802b01420e0c1c2835f006e2c0418f8acd1389043e44389f30eda257426687a509ad04164f2812513e1036e06d89a113e1036e4f789e50dfe00ac05089f514c627cc0d28877026e02044f380db045a028401589f507060e142bf89ef13ca1bfc329812914c627cc0d2887716b60abc461831f05fe06a40398105034e1b7436183c115aa156c16c872513de25040878b0d0422256c41541a793de1bfc32987630db618a40e94137910e1d644ec84d70a06207c60e84ce820b207c4178ad3118a2a7c4b68a3b09c9036e4f289e313e61b944f7826f020902864fa8137010200ac06d80a106d2279209bc5c1014103c64f2888716b90286015813713e60fac04089e704ee04a44fa844301420f6c1e882a30552085c0e689e4814327d409b89f313ce) (q (ReplayFast.packedGroup 6 0x132209ec9ef0eb6278c4f8887311ce1cc403682f713e6257402488a3128227ac4f2829516a60a1c2268bc4823f04541dd8142811b1aa4356406d93de278c024806d12821d8c30188710a5a303449886f113e101b602489f3011a27c2024c2c513da01b402482c5023e2ed44af411f93c627bc4f888730e620b1410e824d13da08a4024894113e6228c4f4875b0132273c4f5813d023e23bc226843b092d05d64f78873115e22c416c8761096904f63ae8206823f27cc4ae82a116a501264f189ef027a27c44a08731088627940d78877009223bc21d853311d9012616289ed009204444f440499b5a325c5c086bf18aa0ef44f189ef0ec60b14435813d13e2232460382eb10f2136c68f8d6f172e27944e983c70b1e08bc6c188e70ac6252455f8443035e34a46fe82770a021bdc29889410e6217bc08f8e39043a09340e48e1303662c7c7138e29139206a4488832b1b1635dc0248174839321dc0e4843b11da29bc4438854839327c44f7876316f226e427c88e104ca24d20d7c9ef128227c439885ef0ec621ac5d08a61154a2c9c41b413d823e38e44f7876313c636b45c086bf18aa09dc68f8c970a020b141de89e5172e274c09e81fb09b61bdc4f88d6f119208bc2988c07078e34a415589c7039211ec52c8b191462036455f848b1bfa06ba0e4cc9717021afc62a83bd13de27cc09e81fb09b6347c6b78b9713c627944e9876313e223241e3858f045e360c13b85010dee14c443588e70aca384408f8e391b5a158c6fe81b2827b278c4f289d3172e2e0462e803713d1047e4f7876313c6047c544852c823f0b144f6811f13de1d8c4f1886b128208a44f988a30392240c4f888c9159226e42eb8451027a2e820e4c9f31146159470889e3058a27944e98639049a2e5c4f6811f13de1d8c4358dad12822e0435f8c5504ee347c64b850104520ef41638d8313e235bc6fe88c90e62239c60385ef0ac60bac43c83c709b634a42c786f7138e300409289490e222afc3d38b1f1c6207241608e0514a2362c6bb825307760a4c17d832b0eba05d209ec0e7077604f2129c9ef0ec627c44738731114625045d084f916f21cb414b826304ce0c041298a60852727bc3b1886b1596102414980e708a204f2163c9e510d6204c5ba42c593de279c4f184bf13e221cc49442c193e638442b285de855f00644f5802103e228bc048427397022e5c139852e82eb27ac2a58c6b18aa0de430b8b8902e90aa64f6823d042902861f680a0854709ac16b420398aa27ac635854b04062c62150c279049a1d7214ec5b716890a5637f875c8523044414d804f015a25fa0bacc551472285422781750ca90a3e6c5841113a109f63758621056d095662a825484f32d244f642558e26095213bc3bd001509ce5c08bf913c509be62a8329064609bc5fe42718a2a29bc1f389f084df11ec48d8680835f27cc70881ae84af0dbc28f42099a6a136c5898209171e176423d89da84ab2f645fd8456849712646bb42078b4627ba0f0c9ef0e62254427d416d9a6a123c2114007800e27d2087c88d021d05ae5d481e0800f1db4003412382de05ac0b8816d0639001e00389ed024611cc4f289f1110e03ea091c76d13e2001c4f689e5110e048c05480fa8247048c4f3800713da044427a41a98f1229443888e050f5e386c71981a88257025c4d74049910e0122091c76d000e27b44f889e5024611cc44380fa8247001c10389ed033e09240918389128604aa103c12313d627c44f288a30bfa26844a182070cae18cc26f8acd12ba24e20f4c3f703d100263838889001108b605e8aa11435048e003824b13da09244f8822d0fe60bfc17e83c502461372116c76d13ca221c003822d13e627b44f8844304aa21dc214847301f509563b689e5110e001c116824b13da09244f88943132a0e2423980fa8497092c4f282f713e2221c3b680fa8497001c4f589f113ca195c11689f3088627b41258877085211cc4588966849727ac4f889e50cae08b44f98443000e27b42fe89a11286092c23882070c661772125c00713da0044045857f13a907a612781e8845f1f8c5bb422d800e064c4f6422393ae264a10fce390c1d086e3b6876a842f03fc718848c825704a40958914841f10ec5624207915e1d2a0e4c48d0391080e50f89ad0a5d07de6fe89708393041c0e441e78bda0bea065c15b01960ea20d7cb1f0aca06ba0f2c8770d7107865148c010cbe2aaa0d7c7a7035d077e07f83fa8353042c0d441c981fe116a0dfcd8b03c2274201bc36d12f600da0d9c78712921c440f241af821638c40d4c1a908b506ae71883fb0353183c07f41579c0a055a0d3cd350f062efc37b41a5890e368c1bd41699b4212020afc9f90f55056652387aa82af291c71041379b22369a092cd8f0f1504866c78da6823b1d3c3a9400b80161d4208dc74f0ea1042e733872a820f399c29a40ff9cce0bb207ac10713e503ce2a78aee8117022c4fa40df801a2d92050c449049502760b489e8813312ec4f74081960a27b203ec32113d901660cb811a80af26f42cf403785e62c6a003c76d000e00dc01589f10e1a015c45e8b110c521c644f2405792ba00de01b89f1021200aa01bc02b006e27bc4f88a9113c900de4f9803707e6015c05082b313e2268401589f506aa010414d8099088a03dc03f87ff13ca0a8406f87e31522) (ReplayFast.packedGroup 6 0x67c0e088ec801704cc0058133013a27b44fa813113e600fc4f589e901ee111402483f300fe0e0413f875f036608841118179067a0874027817701360582099c9e3021227c2040c9ed0c42020204ec9f5007e02744fa813108e6278c4f287b313e1027604e800a826327a44fa89f3007e27ac22280f7048e062c024813113c6279444180de8263004400583f304fe1b543af8221044623b440a817905360d9421c82e10265037e3b68a6513e1024e4b88216807f27a44f880930092087c01f89f313ea0dd40d489ed0326278c4f289f3110e2cc2049c9e313e2279404987e3151d024e09889e713e227a4111821f13e627d44f189e501be00fc3af82210092024c43b837d047a250c0c98a8f0bba1fc43f68aec8263278c4f8886513ca04c43b6826c826327a44f189f110ca2794596822f13e627d4024803f0442024c1be821f0522188c14d875f047a2f7409a844303d20d3c4c481311546044443b836504fe0fcc4f289e3040e28b40fb88e5130a0afc1ef821d06b908be4f1815313e107de37f872083bf2bec3d7810b07f603fc0fb81de844727944f189f110ca2cb210fc9f5043e11cc4f289e313e22194596422193ea27944f18887119d087e4f1815313e1024e4f983f306ca09fc2218651012608761f9829b1312200c489403f93e227cc4fa803f06ea27944f1821d13e6237401f421d910e219410e885514de110c019421d93c627d42388152842f38b410b420793da11cc08881930452150425141fb83a603fa0f8c45508fa34ac20041e593d22fcc47e41df9c66087a083ce31020d074e718821e838b34ac4e3410b9c72042a092ca290249069e3c2812482eb14c4092416b8f0a1e220aec715144d01d603a89e282830dfc0ae411f869e088a079c11f13cd03ae4e680f281d303a44f540df84fa27b206cc37503c9017602e89ec811714bc4f4400f801e037a02fc71f0091002e4f289f115c600fc4f589f5031627cc22289e905ee022c0d38d8317022e5c4f189e513a600dc60d86050e7a00fc35f887b03f6017c005813d13d6152c6358c7313d231541398af902d635bc2cf812513e234d45d489f5031627cc07b844503e238e4571807d01b205d460340d993e637f44ba854b17022e5c4f189e513a600dc302873d18e609cc57c8d3513ea384c29f8d2b0932036423b867b12ea152c0c580eb028205b2075cd831ade35dc6c589f10cca1c6c0758b1f02d21ebc6cb8d9903a620fc44941a793ce05d44f8408b93da0924239808b06ee0044154417593ca27d417b89e302ea1bac3b8862116422fc411f876d10ca15220bac8710c85050664a847300222e7a09ec47f034d026626d8999034d00fe0ef89f5032600fc4f189f110ca077c3b689e513d227d44f98141013204f40ba414193c627cc4fa89e913ca221c0ef89f1007e110c015876d03ce267c07d88ed06a607140a0413d8eda27942f3888703ce04445da84a2807f31544fa89e513c6221c3b681df13e2079c6b781c917021afc5cb89d3006e21ec60d86050e7a07ec4f48e391a6a002c70989f30092267c5478a6501f623b43f887ed1b0610dc21c8dfd0886257c438801101160d4c4758aed13ce301c1e38593164a17744ba8111173e00fc4a08255044231a43eb8547120e348423f81a70b3e0914127853f129205ac0928aa9093211dc37e87a70cca04f20f3c47301f5077e4f189f102a727944f686ff110e2a3c3f887ed07f2054c15b814f09a615cc40641c393da09f20bac50713e21f8c43289e70dea144c4d081751286070c2e285c7070e1b5c16c85f303cd070e4f889a1051906a61ba892a83071db44a1847308e21d5c0c186330fda22bc4278a5f0f5a24da0c1c76d0eae2f4c259876d0eae250c49985dd17a622c456887b7177506060e381c312d505fe6168c2f02fe060a0bac9e70dea05d201bc03713d105e613f8365089505ae69a816a82eb189455740998a0e05d40c0850702ea05e45fb4049809206344f789e310d627d40c5819313d627b44f88731013225043b181af0bde0804535836f16be1f343cd8b4d142614242b6409993ea278c024819313da02644f889ef0e6221ac4a089650bde06a204cc9e313e201244fa819313da237423782f7031627ac0c689f3102227bc3ac886b01321cc44a0896510e20a7c4ae8b430bde189c3f8851f16be1e4c52240eb95f61ebc07581d38216183c0ef40eb83ee38ca024c04913e901b6075806c83930a744f241b393e609fc1f9840481d3092407441af916230320d5c75b0fa901264f7876313c601244f88731128217bc0e9417587f20ee2024c9e313e206ac4f789e313e221cc4b289410e622edc3ad804908e611bc4f68a7313e6110c0ba8c0d134e1e6c5af41ab93de21cc3ad84f713c906a63ad8757109609843cd8627147d05d64f789f110e61cc443b8175085a142421d87f10ad904f60858dfd163e06aa086c6290ece24c2036c0e5021901264f789e3009201b409e81a9128211144f8873110e61d6c1c987cb0f921f3417b889910e20a1c28785d511ba20ec4f289370926258435041a993de250409e806d0092278c4f589f10e6221cc3ad82f7088621c44f28295050e10ec21741438a32279209ec06d058a27bc4f189f31282228c4f48a730eb6045417b89f10e6221cc09e84471132277c1438aa50a1e0c042ea83bb04be)))) (q (q (ReplayFast.packedGroup 6 0x4e401781a70012279c4f7873108e602a43ac89e5110e06144f58139005e064c01a81a9099e14dc29085ad0b86097c270857717422c220d4c009008627bc39889410d61069e05c8adb03420bec26780050fce04fc1ee8200834327942908be0833f04e40178009045602a44f281b5037227c40cf89e70512068426888870f4a131410585c90b1627bc3ac86b1123a1efa0d0c19f13ce00244f8828905ee04e4054847305620d7c5ee89ef06b6250446581ff08a6211c262419f93e200244f4822b0152064c23a824f048a04a4239819f03420bdc15280ba834325444f7419f85ee002405489e9036a08ac0c98475049e091409481a108e6076c15280ba827300240c9822b0152093423a89e8805f27a40cf89f10012001c4f280a908e608ac4f48129005e064c23a824f0ef20a944f788c910e61cc44f382f70272203c0ca87d1029601643e98077033607440ec8085087210dc0338545154616f41a8836106360dca0cfc2f713e2002411580a9032611d41278245025211cc0cf800910ca26cc00781e1096e17044f9419f93ce078405dc23b13662eb440a83d307ca0f442e08ac2801f11cc00480a9175a06144f5822b032611d41278245025226cc0078473001202a45d682890456064c23a824f048a04a440a8571017605c44a0875b152e1aea007c9ef06aa08ec020800f001a04d42bb84348177002411580a9032611d4127824508e602ec4ff41958d1e279a09cc2a5001227a43bc89f11192279c115812913ca02a4239802f13de21cc07187d3033602142a28575159102360fa808d13d500264f280091106278c3b68a6513e104be4f7895115be28942fc8874817715c405d40c588e602ee21c835906d502b643980ba807327bc3b180c4801f02b423789e70452003c01c879902a2172a057c0af025e04e44ff409990f202620c7c007015505e626d8d35162608245c78a710fb900364f280150dfe00320bac35b02ea27c20bbc2d9099503164f8886102e9000e19580c5000501165cb89e518aa057c2ec860508f601120bac9ef0e622a92096c9e7046a0f8c504813a805b0ae4096802c82b316c416c415384f601a201dc03b16a904de11a80b5149e23ea099c3e31412038432180bd0592279c099813a801b08ac006818f026301dc098413593ce27fc55183df027d04ce072868a826302145ff4123937227c2090c9dd1261041e4f1800913e20422055c00913e204244f1407b92f2360c03d408b81162eaa003c00713d102764fb813105ca2742045c09d1b31020e508867e80f7020c0da808a80eb01ec2be807481271f8c50340579b5a1e0c02b817512921c44099408b9b0635bc4f8894902420a3c48340839ade163c4bc8d6f13e2252409081bf0ac5014e5a58c11026d01265cb8c051722192c5cb89e5143e014c045403f9ade048c4f8400993ea27c4004807d08de2b8c4f24009801227c201bc9ed07fa0fe436840098012064c0c589eb02a6278a015c9cd04ae0b62004c0090056278c4f28887039227c400588a31286278c03e886514da145c0bc83751741002601589e9007e002c4f2800900fa0dd443b89e713c6221c3b6895d099a00dc4d489f110ca2044024876d13ca221c1fe8bc716c60fe439f893905b207ac49d893f1785012621e8852807f27a44f3802b13c627c4432800b12ba279444388a3166200dc2268a61076d00de0e489e504622d4c37f82a0805727c405589ed001617044f289e900fa01244f3802b07ae2b8c03e89e7022a01241ed8155010500ae00585651bfa360c5c089e313ca274c5cb80370d7e02ac64a83ff10f6065426d89eb0a9631ac4f689e90056315447a85d9092201f46b78c07162e279c4ba8655038a00fc0ba84470092154c0bb894908ee01fc6c58bab02b2204469a88f3151e2b8c4ae852d102a1fc40aa8b8b1c2204d46908b1f0dfa041c38d845b02d2024a055c9f113d227ac223807d13ca02ac4f389e303de12e44f1886514da002c2d0876d0876125c13840ab849218e40558afc82472524090826f1765020e03e80490aa6279c1b282f713d623dc223818b0246210c0418b9d027d05e64ae84cd15fd05de4f58323120e02442b484d10b6e16bc459415f8fba1a0c0af416b992a100c0afcabb123105764ee8b1482af113c20881f880fb01f44f889e513c61f8c547407d93ea278c4f2807d02ae221c0e489f11286002c54589e311461dc44ae8865102229b4556881f0a1216142eb415793ce01f44f1815702a627c20abc00b1146086c1cb893f13c601f44f2888703921db445b8603001225744f4819313e22a3c40881e701f61fc45768bcb067e09e410382a1049a29145a98281089a26a418685b9041901f64f8807d13c6219400588a30eda1df45d1836f0a92279203ec07d13ce002c451869080fb27ac4f4807d13e22b8c4f2413593d629dc178844f0822202413440e982be042c1fd8dfd01d100fe69a89f7007d04ce3d38abf163e042c0e980ff07f504c630a8af681d3055c0fd40df82d62adc0d3409d9a6a35bc4f88bab174e365c19483af0e3501fe69a824a809f1fac251400b93e6002c4f889e511ba2b8a01fcc1f177e0572005c9f313ea00fc4f589e9001601fc01589ed033e03a4027876d13ca221c07d89f0809f27b4239804e80ff278c4f2888301bd013e0cf804f060a0c0c1a18214809f) (q (ReplayFast.packedGroup 6 0x21840028205108e2504465400593de004c43b8107002e0be44f589f513ca1bfc06280a30336021418f89f111ba27cc0048005108e15742ad86d11046099412e8941156900164f889ef10c2004c43b8107002e0be44f589f513ca1bfc06280a30336021403b828911ba27cc11a801513de004c43b89f5020e063c00b80c50146066c04282f913d611bc5d68199102a01dc18f89f1051223744f9823506b2001421d842f03a2075422080e7154600b42b580a512a2030c282402d93de04544a0844d10ee003c09f840907aa0ed404680af0cd61a32002c10713e227bc430801310ee005c17c89eb13ea279437f80c5014606640398077051223744f9823500b200b43f3800512822c3455288ef103e21145e381a1158100b611a8877170e03ca00acbff12c629a42a2800f0cde1e5c3cf8299129a0b0c36c4013818a041c4fa846f002e028c5d68199102a066c00a8013006610ac5d08441061210e4551834d12161d0c050401791ba27cc083802d01c6005c2e08a4a802f27d4062846f005a0e14019844d032e10ac08a822501f21db44f88ba1002e041c14488dd13e627bc4308941025e239c0078b7d1146048c017881f13ca22fc346402d820e27c401683550e861db447389f5018a11bc01680350aee00cc21f810706a20d642208aa3089a1a9c4f582d700020d544f7874313e223744f980a1152a25744f988a301a62d4c3f8851e814327bc08389f1051223744f98115114617044a0821913be2b7201ac10706aa27bc4f888dd13e627d423780c5061e00d4159880713ca13544c588110eb6135c4ec80a10f9a1f243e589e5102227d423780090876266c28a870313d61bfc4b189cd1416050c3d2862f01a2183408c828b0c3102860508811020e0d544f7835106b20cb43a1828908de002411a811510ee016406783dd07aa0ed409a817515be23641138233050e05441b78265120a229c19584270da20c6c55189eb03e61182067c9ef00b212ac5bc40a18d4e00cc4ae89eb089a1bfc0a1888508f100b608389f1051223744f989f508de031411a811513ca047c067824d0dfe27ac35380a10316111c43b83830aee20544488899055e22ec01a82b3005a0b9c4c9898b1666270455189d9026a051c09f894713bd033e06289f508de044440a811f020e279411a8115110e04b446e89f313e220444fa846f018a279444380cf13ea002408388dd13e619c40bd814f13e220444f2811901d5033e07888dd13e627c440889f508de031408384d509a2134c403802b0aee00cc4ae844d019d03c650580f10a060534187857700662574226813911ba228c4f9413996a6082c406412d93d61a9c05084470a2a0e0c2bb88bb006a201c4c984d51546223c45981ed037a04b209ac3dd07b601645a8412d8ae2051a08fc3d9046d04464fa810713ca27c446e89f3001208d408a818d031627ac088830f006a029c159880709aa262c4088a0b01e2140c2b588a90232047c0d68129818216f405b411f946e04ec4f783dd0eb2276455a411984ca1b42088c9f5031627ac0c689e513e223744f9846f001203142e682d7089a00043688927110e0fe43f8851f0a4a2bc4067c8a316a5031617b89f4817701dc1078722815321dc40040958456166a041c943025901be0378a9303b210ec59b4075910e03ea024c04900ea27c455889e5165901d600489f48093280c00489f4808b063c62a8b9703ca23d4022891912ea0122007c0430082261a006c9f100122b8c4f24009801202544f7808313ce01040aa835505ee01d40078193015211cc43889e9104204444f587a3001a093c12280bb13ce0bdc08f86930cf60f8c1cb89f2817704d440a4095801e0bdc239887113e201d44a08763181a27940868bf48107003c03a862105ee11cc3b688710d7101d600489b313d1003e00789f080b3254443087310a2e04bc424825a805f1cc421d825912a5003e4f48009005e0d5411580a9032611d4122824f06a20d6423982f7102a0d6c094800f0ef201d4007800905ee26cc0c984730a5a01644f9407593ce2a8c2b8813f00862b2202cc7791535003e17b819308e60164004822b0152064c23a8245049e00bc1a8835908e60bdc1aa881513fe01d408c800f06b604a41f289e5110e067c09c83bb13de1cc45d0895d0b42090c4b2803302c61e5c3774075801e11cc00480a9005e0d441ac822b032611d412282f706aa27bc40a83e5025226cc1e8876306ea27cc4ae85d280b327cc296400f805e0d6c17b800f13cd00be17b8009045602a40c98475049e0914094802f08e6016415280bb13ce025442b800f00820f6c430808280b311cc17b8193018a27bc02c895113ca00244d9861f01521d640c289eb045615ac03a40c593e614b203ac98710220dbc03a815880b300244f781a90086069c0e589b313ce1cc423980a90eb2064c17b881513ca221c0c289eb0252067c09c8861130e2374007866f15660ab44a689f30f9603144088963103e182c2ab8195001206144f5822b0152064c23a824f005e27940a5817302e2016430c87d30be20c7c270873f05b207f40674195832a038c3e9819b010a1ef441181b389a627320d4c9e70012064c17b818513d608ac0548475025226cc0068861001e0ae43e980e30aee21bc0a58194834f00244f380a913de1d644f28887030a27ac1158129033e) (ReplayFast.packedGroup 6 0x27945718009002221dc2b4818b13e6111445788b1002627a44f980ef13ea111400789e70c4227940088877110e1db40c58a33073e026c0b28161049a2fac26a803880270b9c4f480f701b6120c11c8029008620342ff884c801f009c4f28ae3002221dc443876d13ea00b40c5823500262ae445189e9001e27cc22280f700520b9c3f3858d008e01dc3108b47146600d40b288cd049a00e45f5404793ea08d401389e515c627a400888770eda2ae400788a313e600a4173806d008e277404b4047802221dc4fa802d046a009c0c589e515c6004c5a389e9114627cc3b68a33030e2ae400782e700b21634089807703220b5a01cca690d0a0a0a01ac19116f500a603c802911e60d0c19880b6805311140c584a9066a0cf41a58079142203040848062802327a401389e5110e1db44fa802d031600d401389e5110e1db44fa844513e22b8c01480170c86019417b89e713de08d402080110c4e18a44ee836f151e011c173809700d9004601389e513ea1db444389f115c6005c03289ef06aa190c4f38041046a062c222806f001203dc2ee84590106039417382af0d0a199c534801109a62dc201ac9f312ba17044f38235013e10ec4f88ae3002e019457288bd17261df401a803913ba0f8c504836f038e0d5401282c90d9a226c5478031149e22e4195833f0686021c035881f0e9213443f087c6808f0d54020823500f22844527833f00c500a64fa8445004e279407b85690316078c3b68ae3095e09b400b89ef0e86190c4f3823500820044173806d01ca025c04181208023007c03c80db00221512013c9f50eda27a44f88029004e1f8c44084af002e216c4f7874300921f8c3b680468093190c4f38025008203841f18b93126e27cc0ce844501ee02c2014c9f113d21db44fa84470096005c17b8c0f005227d40258009192a02440168c5518360bdc5cb81e510f2136c60789e9002e00946c189f106461db4227802103160e8c1b08367065a0cf469a8099102a1a9c28a8dfd10ee10ec21c8d6f02b6190c19b89e7180e05fc5c8815f0b3e252423b80390082019469080e112f20f8c4e88b931b16384c02440298052008c43b88a309b100a60328017004a1db44f7835505ee111c18b8a430c8624dc4f38ae1059e040401440b18eca035c167404790ee228c4f9844501ee2884519862101aa011a032c0650e6d00e64f7803900cb25043f887ed035e043416c404b93e21db460780fa809318f4050403b8bb23254024402985ee0c52013c41313e1001600289f48023253c2bd80b4801701dc05180b6800b009c4f3800b00220d54004800513d6034401e801d00360064440876d13ca27a42b08a8d02de1354269894f00ca174448b89f30cf600a431389dd17ee03142bd85890076227406181ad038e0d2c1a1842a80530adc5d28579000222ec44e402780160044004800513d622043b6862113ca27a42b085ff002e134c5e94011882627c2002c0d3005a152c62a80d1003a006c005895508220184440876d1a6a00240028c951bfa306c04880cb13e6384c025818b000a032c4f9844513d203dc005835511021db431086270c52279c3fc89dd02de216c0628b15004e062c00280cb13e627a431089e70cf605bc4ee862901a221dc2e387fd063e06044f88109006211741a58010804f2634014816113ca093426a80270fca29a42bd81e30376293a025cb1112c2039c3b689e914662c441aa8019004a012c43b80ab01522504099810913e1012e4f4867b004a055407b8355031600f41c5861d13e2012c08484af0b120b3c058818916f63022073c9e7180a27ec5f389f11ade21e404c86730fc6042425784db10b62e0c69089e5172e218c23e86050cfa2c4c4bc817900fe1bf406f80530e3a11dc00a81df163e05a4050848704822a3463540d3882627c2065c9e90eda257406585c11146279c0ae893681a3002c11c822b019e120c15b824d046a27a44f389f501a227ac40c876d0196250c4f980a913c206dc3fe40d1882627c2067c621046a279a005c00b00fa27a42e0855281971db44ae89f116220014209409390ce0d54049405d939a0172062c23502de18ea039c1070146066a037c6ff00e5012e177804a805f00bc4f1406b80d601ba061c0ab028102fe58e81768177063c101408d8196023201dc03b13c502be43889f4813b027403f40ab915a041a052cb1f01431e9c08581d301fe0fea048cc1b031e31542104007800e02aa046c565001500164fa800913da00144fa800913da279c46e85c113e501ce126809113d101c605f8a23016901664f980f7088a04ac327404b809627a201cc9ef128200e201ac07d126e24bc4ee8a2a805f0d54116402d800e02aa00bc9f51366004c4f388dd0b8227ca00ac71d0c61004e00289ed001227d2002c9e9020e045406289f511ba11bc4f980050ef20a9415c80250692225415889ef13d62794443801313b202142908071103e1f4c2bb8225006603e422688a30a75004e002802513d623744f989630dfe27c440882a513de27d444a834906660ae43bc8107051211bc062823514d2134c4e6882300262ffc03b80bb17721f4a009c9ef10c2003c337894d01a100164fa80c5020e08d400b807701460be40cd89eb010a279437f800506aa01045ff4005820e005c17c89eb13ea279437f80c50146066c04289f113de))) (q (ReplayFast.packedGroup 6 0x35bc32a843908d20d2c5c7809d000600fc6c58477002605343f88b5f151e34845c180bd0116069404680e8802722bc4f2807d0b8e146c26980bd019a0052008c08f0026279a002c07d000a003a003c00713e22b8c4f2400793d6001c008807d001d006603e8621019e279c4ee804a8023228c0d5829b00fa0d5401e82e305920f8c1cb4007853627cc00382e313d201341f9827f05b5001e4f5807d001d000e0598ab7024900064fa800113ce000c2e089f28007000c4f889ef0e6200044f389430c4201645d888610ec618d40d7879b16bd000e001806d13d1000e0008c0513f6279c00f800718aa0ef408d83251bfa1884194801913e201f400180370002279c0038621002201f404a8aa700f227c4018886710ca00840c982131306290402989a3010e101c1884021803e27c42098020806f34d42098ae3011e2d1c3b6800f1b062e6470980fb18d20db43d4890d11ea35bc01d8bd908fe015a018c01f13e200c400089e7003e1884008807d012a2a9c03c89f1042600dc3878855008a1f8c375863f088609fc21840458002279c31089f101f61dd43bb89cd0db61bfc4f240378022007c55389f108261fea018c4130041000e00089e70c42004403e809513e200c4109846b08ce000c0c18aa08063121453a801f0002279c31089f1056e1bb436f80310002279c4a1862113e21c0422c86690cce2b3449982bb01f500c625381a31655008600089e700222a9c4f887fb074627943ba877700b9007e00f800113ce00444f5800914ba070c03e800113ce01e41aa89430c4227c419e834b0eda025456089a300a61c2200fc07d0032003a008c01113e22b8c4f240118002279c17b80af0c8500064fa802113de001c03e807900be010411a835505ee007c0c6803100220cec01b80450062017c008833b000e01f44f2801f031a0bdc37f86690cce01a403388bb00020fe440685810d89011603480b500c6101c549403780da27a2008c07d00be00c405382f7003e063431689f1009e27cc4ae89e900da19a4008403180fa017c01089ef00f2010411a835513ca007c00c89f1006204a4443800f151e27ac3f681b31415007e03e802113de017c4f2800900f2006401b807d004227bc003805f1ade27940228d350012325417b8c55172e2fcc1de8d210652007c4f48c1b12ea01b40f286ff10f2026408184db180e37f45c887dd02d6082403b897900d2360c03d847700d6110c055867b12be22ec19d815280d737f4194832b003201f44f98e110aca028458f8bab1b16003c03f89d118d2063c62a8c1b13e2055c0408944806f00c44f8807d0eda2194007854913d61fb401b40698042017c04989e480cf08d403c80e30d4607642038312808b1db44f4807d004227bc02f806d05360d940aa82f706aa08d4020801f00ce1fec4f988a312ba023c497854313ba0b2435d82d305be011452b406780be0084049405f93e22b8c4f2402193e200843b1807513c900864fa89e5035627cc4f88731128201f422182f70012022443b88af012e00b43ad8079046a257c4f4867b00da1bfc035818d081a062c15e83a50c5224941fc852500e20a140338021003e01f4387833b0b5a253c02f40678136017c03388bb1446073c2a2827b166e15e403481370fd2206a038c07d046a01e43ad832b021e133c3e28281086201a419d805e80d7279404b81ab13e6022443b802d13d201b437f867b00fa08d43ad88af00120bdc221832b0c5a01c40a685250cd22f8c492806b013e06d434e84d10f9e043c3878b6f0f81027e03e823500f21d6c00c840f129622ec04d805e80d706ac4f9808910ee00b44af89e900da2794221807d046a19ec17b862d00f201c4334814d085a10ec3ad800913e21cc44a0806b147a017c0ec833b00cd026e063854480e301f403c875b116222bc43b89f10e6206ac00c85c707f2203418784b10756010c16b894b081e01ac038409793ca27c417b81ab13e60d9454887fa8113250408689e513e21d6c0d78bf480cf06ac4f9806701121d6c00482f7088627944f8807d06260c64256827b139a22ec02fc9f10e62250403e80ad15822a5c5ed80c106aa017a049c9f1095a27bc03e823500f2024c0208021003e1bfc2958bff157a176c269894f139a293c541852b00fa15e4441878c810727a403e89e7046a012c072811701062452040cb1906c60e4203bc58f0165011e0c78c551836011c5cb81e480df0a9c60b406d93d6062c22382ae80670cd4198803280b700244f686ff056a110c216405993de1d8c06e89f080a7107c550404b93ce03945de404986a22a6405c404793d631ac31b402990ee228c0144045887e2fb201cc9dd0c420512014c4ed13e5009e1ef896e802b2dcc505817c80272574451807d14e62d9c5c989ef13d2277458a800e802320445e5400f93e227a400889f5004e00a44f988af10ee279457187fd08721db44438d6f1bfa062c1c584450026384c00789e70c4230140048c950ad2005c07b8a33168e0e7c60d89610072120c22c80810dda1b7c5c18015139a1a144714015805a31544fd83bd172e079443c84db13322e4407b84450a96062c63589e1048e22cc05d804504a205245548085038a1244082805b185a29a45c781f10f72037c4e8816d00a6005423b80a48073093437f89e08053228c0084013801e279c31089f5004e) (q (ReplayFast.packedGroup 5 0x10c39888610422016400088f1001e27a44f5800700fa001400d800f13d627c400189ef0e6225043b1886104220d1447881af0c4218d40eb802a800f279c11a80e50fce00e44f281670dfe140a002c07d000627bc4a089f10ec6261c02181ab13e62184398805913ea0004002814d061e18a431a85ef021a07ac50980a913ce08d44f4867b0bd612bc25280af13e6110c0ce867b0bd61e6c019833d0696162409380f5010a22742d54005800627bc4a089f10ec606bc5af888713c9000e03e800713ce01044fa8235000627c44f28ae30dfe07341aa8005014604c4039400593ea27c44f28ae3001a27cc221807d000e279c11a89e90eda00140768019009628cc005400593e22794571800713ce27d44f4800d13e619ec4eb844300fa0d540e680030dfe0104002876d00020b9c13a801113e22794571800713ce27d44f4800d13e619ec4eb81cd110e1db44a083c300ca06bc43b836f04d625ca008c0e107c606bc008830f014e201c1b784d5151e29a405e898f00aa03f416640118fd60a8a006c07d06aa001c4f38041000a27a43b6800113e206ac4ae88110106150c5e582e716fa0c7c2d2400b96f60df4399400793e2001c3b68a7d13e627d400189e90c422d1c221819d0c8622bc43b807d13620014000800906aa0bdc4af81c308d2119419e834b13ca1bfc44385ff00ba016c05f84d3086e010c05e8b030b4e14ac07a80ed074e0e7a003cae313c9001600289f300fa00f44f4800313ea27c4221800706aa002c4fa800705ee01f41aa8009000a27cc221803d13d21db400186210c8626c406c81c3012a02bc1a589e500a2221c2ff805b0362004a005c9e7046a05bc00886270c52277401c836f00de2794547800b001a1fac59c81ad06960142008c009056e279400489f100fa1b440c686690cce0034547858103b900364f3867b046a0d54221803d003a006c00589d7001a128c216838b08d20d2c0288049005e071c06480270275001e4f88ae313c900164f488a3011e2e4c572815d13cd000e4fa89f100fa27ac0c589e9088e003c00889f301ee279457181cd004a0be4001823502de001c00189eb00fa27d44f889e9002227cc4f28ae305f203dc007876d0c4203645a38191006a0012003c00d085a12a4003834b168e189c31489dd06de06045478050801b0df43f58b7b182d001e03e82f903222dec002c06f0311000e4f5800713e227a44fa802d002227cc4f28ae300fa0d540e6888701222fbc0068c9509b634d4223818b01ee011c5d48b97048e37f4007801b003a25540028d83007a1044030854b18aa31ac08e813d183600044f38c050c8626c45c88029015e) (ReplayFast.packedGroup 1 0x27d44f8800115c62792000c00913da00044f48017020d0006002802300360d1403e800313de25044f88763130e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404082008008000000040000400000000000010009000000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404082008008000000040000400000000000010009000000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404082008008000000040000400000000000010009000000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 84, 87, 100, 154, 174, 207, 219, 229, 235, 242, 250] 0x404082008008000000040000400000000000010009000000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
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
