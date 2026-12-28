import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1538f6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xb614c2581b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x18e23c44887) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629c528a3) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462885)) (.fork (leaf 0x1c61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a2540e815)) (.fork (leaf 0x10f1ab) (leaf 0x15369f53c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x2bd)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15a2744680d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x6604c)) (.fork (leaf 0x1ce2a453887) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1161fb)) (.fork (leaf 0x1422744a88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16a2cc51893) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1887092ac)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xba1542681d) (leaf 0x11b886))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b46686d)) (.fork (leaf 0x13623c4688b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235469895)) (.fork (leaf 0xe21a428831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ae32463887)) (.fork (leaf 0xee19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x10817b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213424845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1c21842e859) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x10e1f5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x9a11406805)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc216424819) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x181efc2a8)) (leaf 0x1822e454899)) (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444885) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1131d1)) (.fork (leaf 0xe21bc34831) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c62ac51883) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23d46c879)) (.fork (leaf 0x1722844c819) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0x116a2b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1c628c31823)) (.fork (leaf 0x1da2b45288d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c236464899)) (.fork (leaf 0xfe1e43b867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1722a452829) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1131cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023f47a87d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ea394718c5)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1722d44c895)) (.fork (leaf 0x1161b3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 92, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x158880)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1be1842f85b) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a24446885) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x4e01c)) (.fork (leaf 0x15a29442825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1822e450841)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13a2644a885) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1f21e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1be33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c23045089d) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d2394648a9)) (.fork (leaf 0x12a23442805) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1842e85b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3185309611021c41006) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c234464891)) (.fork (leaf 0xe21bc36869) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ca32462885)) (.fork (leaf 0xda19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1ae2644b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x14226410819)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1be1fc2f84f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23a468871)) (.fork (leaf 0x1422444788d) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x102175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7c078)) (.fork (leaf 0x1722c4548a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61b435863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722a44c889)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [83, 88, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x15787e)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x10915d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x103133) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15626c4788b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x2023e4788e1)) (.fork (leaf 0x16a2b452885) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x19231c43847)) (.fork (leaf 0xe21a433849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1c234450861)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf21a42c849)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f841)) (.fork (leaf 0x1c21842c821) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1181f5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21dc34859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1f43886d) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1822844e899) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14621c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1847012aa)) (leaf 0x3703e0600b916c2d04c038)) (.fork (leaf 0xfa1842e84d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15222442809) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b434851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c31827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e45c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c68861)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x16e2cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (leaf 0x1c21842f859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23644c859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a20c02803)) (.fork (leaf 0x1722c454829) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3346584d)) (.fork (leaf 0xd618c2582b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722d4548a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 60 5 (by decide))⟩,(low h 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [25, 27, 89, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f84f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a27446885) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x60040)) (.fork (leaf 0x15229c51827) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462849)) (.fork (leaf 0x1d21e438869) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x10d1fb)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x20230450841)) (.fork (leaf 0x1c619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a885) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c230450891) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a464869)) (.fork (leaf 0x3105208c11021441004) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x119802)) (.fork (leaf 0x1ee2dc53837) (leaf 0x179eec2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17def42a6)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x18e23c43883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c234466891)) (.fork (leaf 0x1de1fc37867) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219431825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc74879)) (.fork (leaf 0x117195) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x63e)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x114a27)) (.fork (leaf 0x15e27c4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x73)) (.fork (leaf 0x1ce2a453827) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x360680c918c31044048)) (.fork (leaf 0x10a169) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13a2544681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a25446885)) (.fork (leaf 0x1762dc59893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(finish h)⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x188f0a2ac)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfa1742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13623c45883) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e21c428831) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x2023f4788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce32463887)) (.fork (leaf 0xce18c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c236450861)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x19231c24847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1822fc5c841)) (.fork (leaf 0xc216428821) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1141f5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc3a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e21c07807)) (.fork (leaf 0x1762bc568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43284d) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c23045089f) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12621441803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1722d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15587a)) (leaf 0x1f23045c899)) (.fork (leaf 0xfa1842e855) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15226444885) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc28831) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xe21a418829)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2c851) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c899)) (.fork (leaf 0xfe1e43b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1722c454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1a23346584d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x14227c4d88f) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1f23645c899)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x18ff182b0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be1842f857) (leaf 0x11c888))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1e43a855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5a034)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d2344648c5)) (.fork (leaf 0xf21c434849) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x11519b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fa1f43683d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1b634c2d853)) (.fork (leaf 0x1822c456831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822c450841)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xc6585308))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d62b45588b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1c437867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c22844e821) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023f47c8f5)) (.fork (leaf 0x17e2e45b837) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 63 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x180efa2a8)) (leaf 0x1722d454899)) (.fork (leaf 0xfa1742d84d) (leaf 0x11a884))) (.fork (.fork (leaf 0x102131) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19222443885) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e238468851)) (.fork (leaf 0x1e21c43786d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a31442845)) (.fork (leaf 0xea19431825) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23d474879)) (.fork (leaf 0x1722644a819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x820f41081d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0x11d88a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14224447889) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464899)) (.fork (leaf 0x10a175) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22e4548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b632c4584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10313d) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x10d1b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x18c7112ae)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe1842f85b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x10b133) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1962ac4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x109145) (leaf 0x10e201)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x17626c4581b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfa1d43683d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc21742884d)) (.fork (leaf 0x1622b454891) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1822e458841)) (.fork (leaf 0x380400610b816028020) (leaf 0xc458123c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13a25449885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1c43786b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1422744c821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1d239c648a9)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ea2d452835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(bitC h 63 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1857032aa)) (leaf 0x1171b9)) (.fork (leaf 0xfa1842e81d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a44c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c436869) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19e32463847)) (.fork (leaf 0xde19c31847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23645c879)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c50861)) (.fork (leaf 0x102a03) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1141bf)) (.fork (leaf 0x1c21842f851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1a62cc4a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x9211404805)) (.fork (leaf 0x1722a444829) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1c43686b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1822e4588a9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc3085f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2344280d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23846c8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1d21c434849) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x110a1f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1d638c35863)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1aa334648c5)) (.fork (leaf 0x1c619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1322540c815)) (.fork (leaf 0x1d62ec5582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1c43784f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b4758e3)) (.fork (leaf 0x11e22443883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb0559232)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x17d6f32a6)) (leaf 0x1722dc54899)) (.fork (leaf 0xf616c2981b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14e23c43883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e2384688cd)) (.fork (leaf 0x1de1fc3786b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19a32462845)) (.fork (leaf 0xea1a432863) (leaf 0xc958b240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc748b9)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13225c0c817)) (.fork (leaf 0x1131ab) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2bf)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e23c4580f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x70060)) (.fork (leaf 0x15229c43827) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x107169) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1422744681d) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x19231444885)) (.fork (leaf 0x1762dc598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x188709610)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1742a81d) (leaf 0xb7567236))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15623c4688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e21c434831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x2023f4788e1)) (.fork (leaf 0x15a2a452825) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae32463847)) (.fork (leaf 0xee19c31827) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023846c861)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xda19426845)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1c21842e821) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1f5)) (.fork (leaf 0x1a626c49883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc3a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x6a0940a805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(prev h 61 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x181efc5f6)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xc21742a84d) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19224444885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c437869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xde1a433863) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23d45c879)) (.fork (leaf 0x1b22844c819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c237c6c8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe218428849) (leaf 0x15229c14827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea654a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c236464859)) (.fork (leaf 0xfe1e43b857) (leaf 0x12a824))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15229444829) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1181cb)) (.fork (leaf 0xde1ac3182b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f47687d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1822e450899)) (.fork (leaf 0x1722d459895) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 59 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x158900)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f857) (leaf 0x11c808))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1b232463889)) (.fork (leaf 0xe21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1e2304588ad) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045c841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1f21e434859) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1c43786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x105603404))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023fc708df)) (.fork (leaf 0x1722dc59837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1548f8)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xc21742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15222443885) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234464851)) (.fork (leaf 0xe21bc36831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19231442845)) (.fork (leaf 0xea19431845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a22444788d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a8c9)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7f07e)) (.fork (leaf 0x1722a453889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b63346584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1d232454889)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1578fe)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x108133) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19626c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x128820))) (.fork (.fork (leaf 0x107145) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x20238450861)) (.fork (leaf 0xfa1d43685d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023045c8b1)) (.fork (leaf 0x1c218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43b869) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1c43684d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c22844e899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x184f022aa)) (leaf 0x1101b9)) (.fork (leaf 0xc21742681d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1922a448889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21b434831) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023fc788e1)) (.fork (leaf 0x15a29451885) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a45c879)) (.fork (leaf 0x13a26c4988b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023846f8a1)) (.fork (leaf 0x10117b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfa1d41e835)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1101bf)) (.fork (leaf 0xc217c28821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f236464899)) (.fork (leaf 0x1ee1e43b837) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x3205404805)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ea2d459895) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x2b7)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f81f) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b446885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x43)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d234464849)) (.fork (leaf 0xe21a424829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d88d) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1c61ac32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a25442815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1c237c6785f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x420740c815)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1c437867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a454869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x106605408))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x119882)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x18e29c47887) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e2384688c9)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1aa32462885)) (.fork (leaf 0xea1b432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x13225c49887) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc216410819)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23b468871)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf3)) (.fork (leaf 0x1722a4538a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1b435863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x2023f47d87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x15a29446885)) (.fork (leaf 0x1762cc51893) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [83, 82, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x188f0a612)) (leaf 0x1762cc5589b)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f4708c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce32463847)) (.fork (leaf 0xf21c434867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b62744d81b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238468861)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe21a428849)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1822fc50841)) (.fork (leaf 0x1c21842c851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f21e43b875) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb21240c809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc778df)) (.fork (leaf 0x1422744c891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14621441803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1736df5bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 61 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1558fa)) (leaf 0x1f22e454899)) (.fork (leaf 0xc21742a81d) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1922a444885) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1151c5)) (.fork (leaf 0xd219c31847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c688a1)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xc217c2c821) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a625c4a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23846c859)) (.fork (leaf 0xf21dc33837) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22e4588a9) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a32c6284d)) (.fork (leaf 0xf61ac3182b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1622b4548a5)) (.fork (leaf 0x1722d459835) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f84f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15a27446885) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1e43a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19214424809) (leaf 0x5d03a)) (.fork (leaf 0x15229c51887) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232462889)) (.fork (leaf 0xf21c434829) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x11719b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1e2304588a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x20230458841)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3205c0a813)) (.fork (leaf 0x1d62b45582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c230450899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1816fb2a8)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1922a444887) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xe21bc34851) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1c62cc558a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462885)) (.fork (leaf 0xca18c22825) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x14226444819) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1151df)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1422741081d)) (.fork (leaf 0x1da2c45688d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2e859) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23846c8c9)) (.fork (leaf 0x10c175) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0xf61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1da394718a5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422744c895)) (.fork (leaf 0x1141b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x18c711620)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x42004)) (.fork (leaf 0x1ca2b452885) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1131c7)) (.fork (leaf 0xf21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe21b42884d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023045c8a1)) (.fork (leaf 0x380400610bc16028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d85f)) (.fork (leaf 0xf21d434859) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12223c0880f)) (.fork (leaf 0x1762b45588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18a25442883) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1766e52a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(prev h 62 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x15687c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a84d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e21c436831) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15a2a452885) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31827) (leaf 0x122814))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c236468861)) (.fork (leaf 0x104a07) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x820fc1e83b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x118a2f)) (.fork (leaf 0x1c21842f821) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a626c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11221404805)) (.fork (leaf 0x1d22e454829) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be1842f81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x64048)) (.fork (leaf 0x16e2a453827) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21a424829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1141fb)) (.fork (leaf 0x13a26c4681d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf21d434865)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1c43782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f418821) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1141a1) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63b4758e3)) (.fork (leaf 0x12e23c44887) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822e45b899) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a662e812998be04a609481798d762cc2010c1750043008469441759a3605d60a08d1c804300840bac17102eb00940bacd1702eb34640bacd0102eb340c0bac17502f332a40bcccc902f302ac0bcccf902ef339c0bbcb8b19d102ae0558cde82eb340c0bacd0102eb327c0bacb81194100960b88025804a32ba0b8c17102eb05bc64c417182e205d609f8c8882e305b40b8c17518f10086096802082db04b40b6c17118cd04b6096816d82e6314a096c16d025b05ac096c169025b30f4096cc3f025b30cc096cc35025b3094096cc11025b302c096cb5f18190086010812d82e204b60ba812d804a04b60b7812d827e04b667f812d815604b666f812d99fa04b6674812d99ce04b6633812d98f204b6644812d993204b6657812d999204b6654812d995604b664f812d994204b664b812d990e04b663b812d98ca04b662e812d98be04b609681778d7a2cc2055c025015705b4055c173015705c4055c175015704fc055c16f0157009c055c0ab02ef03940bbccad02ef30f40bbccc702ef314c0bbcce102ef319c0bbccc302ef31e40bbcca902ef322464c4025804a05de0b78c9a804b00940bbc13f191500960ba8025804a31ea0bac17102eb05d4635417182e205de0b98c5482e305b40b8c171188505b60b5816d82da309a0b5cc1f02d704e461040e581ca333a010c02102d705bc0b5c13f02d700940b5c17502d705cc0b5c17102d7338c0b5cce502d7333c0b5c02702d7331c0b5c0ab02d732b40b5cc9b02d7322c0b5cc7b02d731ac0b5cc5502d73104072cc3301cb2da461a40ab999e02ae64f80ab96fa3282013cccf004f32d4013cb83196d0086013802182ea0086012802182de008609f802182e600860b68021999600866668021996a008665b80218156008662a802198d6008663d80219916008664d8021995a00866578021993e008664c80219912008663c802198ce008662980218042039661380e5987a03960728c328043307c010c021184102ae0b880ab82da02ae62080ab988602ae61a80ab984e02ae0558c20804f05ac013c16f004f04fc013c025004f05d4013c173004f05c4013c16d004f05a4013ccb1004f32cc013cc9f004f326c013cc8b004f31ec013cc69004f31ac013cc5d004f3154013cc41004f310c013cc33004f30a4013c02702ef302c608417582e605d60ba8c5682e7312c0b9c13d189905ae0b7816b82d632720b7cc8f02df000c648416b827e05ae0b58c8c827f31fc09fc13f190105ae012816b82d631f2012c179004b05d4012cc6d004b31bc012cc5d004b315c012cc4b004b0094626416b82d605be0bc8c7082d705bc0b5c16b18b505be0b9816f82de31220b9c17702e705cc618417782f605de0bb8c1c82f7410c0bdd041181105e60b5817982ea31620b5c16f02d705ac623416f82e605be0b78c2e82e705dc0b9c173183505de8208177a07e301a0bac16b02eb05c4622416b82de05ae0b58c2c82df05cc0b7c16f183105ce81f8173a07a30120b8c16b02e305b4615416b82de05ae0b58c1682df40f40b7d03b180505b60b5816d82d230520b5d03b02d740e46004169a07205a681b8bfe82bf057c7f941639fe2057e5a28fec8017002c750415d80163a7a0adc00b1d39055e0058e9a82a7002c74c41519d2e002e59d8e9480130024005cbbd00150536004814d9776002a003c009000f2ee40054005800a001e5da8006829300140a4cbb3000d051e00281479762001a0a2c009028b2e440054003800a000e5bc800680030004001cb750005050e000814396e6000a0a0c00102832dc4001413f800204fe5b78002827b000409ecb6b000504e6000813996ca000a09bcb47026f2cf45ab4135968a04d659d8b5482672cf4099cb4716a504c659d8131968a2d42097ca010015048e4f1800a82432784005411d93b6002a08dc9d70015046600581199382002208bc00b022f26fc00441138016044e4dd8008822325a4003410f92c6001a086c961000d042e49a8006821324cc00340fd9262001a07dc92b000d03e6493800681ef001c07bc91d000903d600380f592360012079c00701e7246400240f1800e03c648a800481df23bc00140ed91d6000a075c8e90005039e473800281c31e8c00140df8e22002a06ec70d0015036e385800a819b1c2400540cb8dba000a063c65f000d031632d80068173196400340b58c52000a059c623000502c63108002815717fc00140a989a60022053c4d10011029626780088147128c00440a1893e002204fc4990011027624780088137123400440998916002204bc48500110256004809588fa002a049c403000902462008004811f0ffc002408d87fa0012045c3fb000902261fc8004810f0fdc002408387ea0012040c3f1000901fe1e3800480f30f1400240778786001203ac3c1000901ce1d8800480e30ebc002406f874e0012036c00500db0e94003406b800a01ae1d0800680d30014034c39f000d017e002805f873a001a02ec00500bb0e6c003404f86f60002025c379000101260ba8008808f05c4004404582da0022021c16b001101060b48008807f028c002403d8142001201dc09f000900be04e8004805b0264002402b812e0012014c075000100960378000804701b400040218092000200fc045000100760208000803700fc0004011807a0002006c03b0001) (ReplayFast.packedGroup 6 0x3a92194c0d3065303545a64327a05640b2158c2b1166d07f62e681fd8b8e07f2064c0c9076d0c666b383198e7e35a2189c4bd062727e459f430f8be62cba182c173024d0c0e7518303911a3a92180ceb706033ae4180c32f06030ccc5a642fd8a7e0bf629b8adc85f7241c4d642f796820bde1b682f796c20dca17ac2950d990bc621682f1886604c212bc25716690bbe0b282ef85ce0bbe03d82cd859a0bbe06b810085db2cd4176c0af03f10676480819d93ce292a0cbc19d032f065c09a42cd858e0b3607f82cd96ee0b3204ccb410133142c04cc24f013302641b442e9966a0ba6107825685cb0b94174c843166d0b9e06782e7815a041a16dcb3905b70b7418441259132049645082a0823f047c092c125026103ee5a180fb936203ee07d89ac80472d04011c3690047008c1b942d986d22d020d6c1ad02690b5e3688b3085a30f7409842cf815a0b3605f8130859716545a5403f86d62d02016cb2f005b00b401fc03f00650b2603782ba858f0404163cb5b02090abe1578b36858b287c59942bb96820aee1908368856f0c541b442ab96960aae16e82ab8aaa07da153cb31054f1b34153cbc50d950a9616e8b4a85472ce4151c201061902ce59b80b3966202ce35080b38d9602ce059883285431a5c150c6a1169d089e39a8226853f032c14fc971169d0a76317829d8c662d3a14dcb33053718fc14cca1f0f250a5e48382979216149a14ac6f5052b1bc4185429385aa0c2a148ca31052328a409b428f8712149a146c95d05170fb459f4035965e00d65b08035806a2cba138c2711ea109be1378fb2851309c47a9428784e23d5213cc26f1f6909d659882738d461b2a138cf4b04e305247a6426f9f5a09be0a68fae84db0b7413d422d8ee208b211fc23f1ed109ae11f8f6a84cb08fc7b642639ef2098e21e8f7a84c33f54130c5011fad097e528825f94a609761288b3481f32cc407cc6c701f31b2c07cc0f904bb02e4099425b8a5e096e1278259800e1242127c4f5049f13b409a424d906e2cda097cb33025f1e4c097c79b025f04bc116424b966a092e29b825084930d0459f40a5969602962ec80a5814a092627a8134824b1a94092c125166d091e2978247972a14aa122c33f167d090e59982438f26090e3cd8243825e090e50e813684832cfc120c33d04832e9c1a0413d87b604f61e8813080f70f5c03dc3cd0261004e09e8013802601ea11fcf63047f00147b2423d8a7e08f652e8b3484772ce411dc165060d02962ec80a5814a177211cca1f15ad08de4bb8132845b1da409b4073805601ce116807380e611b211ac0a1026908c64a58231928204ca02cc05904631864597422d815608b6236822d80ee08b6040813084572884115c4eb168108a60858132844f1cf409b422593d608964f7813684431dac110c775026d087e184821f973e0c1a10ec90b043b0e645a1421b8ac22d2a106c63f1681082e02a820b817a03fa102c721040b1c5c09b41ff8bbe2d2a0fdc14d026907e612a8b3483ef17745a541f5a06a4112000c0011e4907ce0008f2283e3000479041ef80023c7a0bfc17f1bb107b60bf8dd683d705fc6ea41e982fe374a0f3c17f1ba107960bf8dce804300846b240e381c6353a0f0c0e31a99077e0718d4a83bb038c6a441d981c6351a0bac1751a4d075e0ba8d2483ab05d469141d382ea34820e8c1751a3d00960128d14839f0094689416d82da33da0e5c16d19e904b60968cc0839304b465f40c1818232920e3c0c1194505be0b78c94838b05bc649413f827e32120e1c13f190504a60948c74824f049c63141c1824e31820b9c17318a106fe0b98c4e82d705ac61241bd82d6308a0b4c169182506ee0b48c10837340dc5fe41b7968e2ada0d9cb470f9506c65a285988357096459a403980722cba0d4c9071685069e39981a78e7604da0d0cb450343294c2a3419b9672066e15f830a8333286c0ccc4b903331d840cac739032b1d1409b4193967e064e4818193921a064e5a08191862a0ce20c7ca51031f294c12a40019e3200060008f1a82ff372c0bfc1431b9902ae2378b42804b05b4012ccfb004b00940554171828e04ca0b6c12d02db05c40b6402582e200960128cc8825b0304096c12d194d05c6096817182e232aa060cc9f0183328405dc0bb01832cc4060c67b01830304597416d998a05b666d816d99ba05b60138cbe825b04b40b6c16f192d04b6096816d827e321a096c129025b05b463b4129824e04a60968c64824f3174093cc5f010b0214093cb31024f19045994085810a049e59781278c7a2cca010c0e3004300846a840e39a86038e0a28d4480430084071c02501c705c4071cd3f01c734ac071c17b01c7049c071ccdf01c7331c071ccc901c732d4071cca901c7038c64f412782ea049e0108127825a049e0b68127827e049e0b8812782de049e69f812782f6049e6a081279a4e049e0bc81279a26049e67c81278252049e632812798ee049e093817f990e05fe64b8caa82f734b40bdcd2b02f72e2466741799a5a05e669581799a0205e65c78d02824f04b4093c16d024f04fc093c16f024f34b4093cd2b024f33e4093ccfb024f339c093cce9024f336c093ccc5024f04a4093cc65024f31dc093cc87024f325c093cca7024f327c093cca1024f049c0bcc6b9166104a6674812999ce04a669681299a56)) (q (ReplayFast.packedGroup 6 0x7a672c81e886ef395c0f441e79ca6079a0f2ce5103c90dd672781e483b30dd40ec41d19c960762094c12903a10dd60948e4c86e338d41c3436b9c660e1a1b4ce3107190d9e717838c86cb38b41c7435d9c560e3a1acce2907510d5e71383a886830d041d541c79c460eaa094c129038d0d0671281298252382219fce0d025304a46f7433d825237ca0bfcdc702fd07166e281c48677370c0e241c39b82070a19ccdbf038507066dd81c0837f0ce40df41bd9b6e06fa094c12903790ce66dc81298252366a19bcd9f025304a46c043339b0a04a60948d6a866335bc094c1291aad0c160948d5a83c334dc0f041df9a6a077a0eec30503b905be69881dc825304a40b74305825234ca0ebcd1103ad0bae68781d683ab34340ea42899a1607520e9c28903a504fe68381d2825304fc09442899a1204fe09f8cea825b04fc6774027825a009a0e4c1c9004d04fe668813f827e32e20b4c16906090a1e1d8830483eb40c40fa4279a06607d20dccbf9037109c65fd81b882bf057c1ab416382c60cc20afc15f06b1058e0b1833284df09bc1b3426b84d60ce2137c26f06d109ae135833a84df09c413c426b84d609ba138cfa106d509ae7cf833c84cb09941b8423f847e0dd20f6c1ed073509961438264847f09c413541ed83da08fa143c2871ec109c61388f5e83db07b47ae4287866e0a1a138c2eb051107b60f68270866f3cf41bb42eb9e760de20f6cf39067d0546740815083d70dfc1ae41e987060dea0f3c38506f907961d1839e83b30e9417541d1873a074672483a0838f38841d3417f82fe0d920e2c1ed0729070e0f58398838307a41d641bf83ce0eba0dec341037b36d40f2416f9a5e0762094cd0503a1030609480c0827f04fc0e34129825205ba09fc1bd038904a6094813e837b070c0decc73037b07040decc37037d06e60de81b98372303a165c2cb066d0f8e1f18425868a2cfa183d02f060f40c40fa41999416066204cc515013103260a380c883fb0ad41834143828607f2039c0731685064e4838192884702ec34040398626130201ac0350071108600484da85670acc59b42ad855a2cda154c2a9166d10762ec8b4a883720ec59b441982861e9a20bc799166510563ca8b3288231e5c599440f90f62ce2205c833166d102641a8b3686df0dbc5a044058d9a2cc2019c033165d100e41c8b3688031b2459843ff93622d0a1fec9b716850fee4d98b4287f3051438a43f7829a27921fac8c1167d052e09c8608828305040a543f38bb62d2a1f8c5e116950fbe4638b3e84a7094c59a430986122ce2186c30d16710c2e1858b3887db1e6c59943eb8d962cc21f3c6c716610f7e2fc8b2e827704ec598436d86da2d021ecc46d16850ede0a383b686e70dcc5a043d5935a2d0a01bc037165d00c60188b2e87a322fc59f43cf917a2cfa1e5c8e116810f2605e83c980ae03fa1e3c90714950f1658f83c594a22b5a1e1c9f1078727b409b43c1819e0f0606b8130877f051c4944191967e06461f481918712064602b8190877b0b745a543bb81020eee04482f687730b745a543b594a60ed658f8ad687672c8c56b416982d230ea1d8c16918710d061a08dde875f0d046f043ad8682378a1d5ce371c750ea671b8e3c874f38dc71c43a59cbe398a1d1ce5f1cc90e8672f8e6085d70bac739439f85d639d21cec2eb1ce10cfe19f8f4487373dbc7b9433d867a3ea219dc33b1f790ce619c8fc686670ccc7fd43318662401219ac33520350e661a08de4872b0d046f3438f9c6e38fa1c6ce371c810e1e71b8e42870b397c73343839cbe39a21bfce5f1cd50df61758e7686f70bac73c4379867e3d1a1bbc33f1e910dd67b78f7486e33dbc7bb436b867a3eaa1b4c33b1f7d0d9e19c8fc886cb0d046f4435d85d639ea1adc335203900960128d6086b30ccc7fe43578662401a010c0211af90d563bb83558eda04da1a5c0810697111c098434592a60d161f38b4284a302ec128c7eb04a306341284343818604c2183c2d30619073e5a181cf82ca11b20ddcb3303771c7c0ddc63701d105ee125817b808a07e201dc03b026105e634e81798d4604ca0bac2bb165d05ce39181738e3a09720b5c4711685049e1a2812786962d32025c04b169903a63c98b3281cb2ccc072c7690f31038e37880e38dea0c1a013c02719ad0086010802581c600960728025825a0096060802582de009609f802582520096093802582e600960b48025987200966198025804a03a669d80e99a5603a60e480e981d232d2072c0e502d705b40b5c02502d734ec0b5c17b19ad039601280e59a7a03960eb80e59a7603960bc8d0e804f0394013c02702d7072466c40e581ca05ae0b4816b987205ae0b9816b824e05ae094816b827e05ae0b7816b818205ae0138cba82d305ac0b4c16902eb06e40bacbfb02eb2fe40bac1bb02eb302c0bacb59181900960ba8025804a073e0e581cf99d2073e67381cf839e0d0e68083439716340a1a0cb33068337741a0c7b11bb50bae5a582eb9cde0bae1758e6c867f3cfc19fc1471e810cf67d1833d800e3e9219dcfb906770c4c7db43399f820ce60048fc2866b405419ad017066b0cd419bcaad166d0cd680b833585964052199cff50667294c7fb43319ffe0cc610d900084ab083c12a432f826a0cbe127832f895614a2196c24f03fd0cae751832b9106) (q (ReplayFast.packedGroup 6 0x7e288801f89fa007e280801f89da007e133801f808a007e1fb801f826a007e6b3801f8e96007e3a0801f813a007e0c5801f986a007e14f801f9d46007e011801f9212007e5a6801f967e007e769801f80a2007e096801f848a007e00f81b889071e34205447d96720ef223ac80f08eb2ccc23ac47508fb2cd423ec47b08fb2ce423ec30b08fb059423ecb4308fb2b7423ecad708fb288c23ec23908fb2d0423ec16108fb059c23ec30d08fb1ec423ec20108fb11f4241c3fb09070f54241c39109070434241cb4b09072cc4241cb3509072f7c241c80509072a7c241c1090907086c241c1f70907111c241c44509071194241c3eb090711fc241c45509072cdc241c1470907083c241c11f055d11965a08465810a119631b846585b211961b68465965e1196190846588ba119223fcb3108ff2cd423fc3e708ff0fac23fc0bb08ff20b423fc17908ff0fb423fc14708ff1c8c23fc13108ff084c0d5447d968211f64a7847d88fe11f659f847d822211f2240cbdf153d11fe5a0847f966211fe49e847f928e11fe4a7847f88aa11fe59f847d854e11f61f5847d871211f6597847d810a08a223dcb3908f705540cd4479941611e650d813688eb2ce41de4443888605021a6ceed069b0d3477543db87b60ada239c88b079d11c6205847187f211c639b82a088db19b4236c679026511962328130807f2d0401fc45d007f11b401fcba1007d031e08780c6879722041e5446f80b230d2236cb4108db0db4236c2d908db0c4422e446b826211ae1e08465842609fa231c93d08c7251c0bc445f842a117e107840a88bb035422ec0d308bb049c1e042fb96860bee4a782fa88b7041422dcb67020d115e0bc82a688ab05e422acb3708ab04cc22ac20f08ab1a7c15744518d4e114634f8132889f07046fa43179d460c5e18b8ea4889b02f45974439821e04ca1d1c7b516650df63398b30856f0c441db429996620a6631b82238ce20f9a013c2eb004f009c68041ad9b3206b61aa8d96825737ac095c2231bd9009e1758027804e04ae681812b886a04ae0958ce6833f35a40cfc19f1acd06960d281ac84a30f9c128c25101d10a1e20b828781ca10e208acce9022b045467340a384fe028e051828284530adc5a040c7818e08a20dfcb33037f28340dfc771082105a631d8298825b074c096c169025b0a24096c1df025b3574096c12d037f05bc0dfcd87037f0cc40dfc1c1037f0e8c0dfc1e1037f357c0dfcd75037f36340dfc025037f075c0dfcd7b037f363c0dfc17f037f36a40dfc33b037f0eac0dfc287037f36940dfc339037f37fc0dfcdfb037f06fc1bece1706fb384c1bece0f06fb0de41bec36906fb0d941bec33706fb002c1bec37706fb079c1bec37506fb0eb41bec15d06fb056c1bec15706fb3ac41beceaf06fb3ab41becec906fb3b141becec106fb3b8c1becedf06fb3b6c1bec38706fb3bf41becef906f911062dd84418b8609fa21fc01d169910e63b88136873f3b2c1cfcec7073f0ec41cfcee3073f3b7c1cfcefb073f3bdc1bec38506f70e0c1bdcf3106f73cbc1bdc42506f70e741bdcf95071d016e02d8b2e86b30e5c59f415382a63bd21a0ced71de90cfe76b8eee867b3aa475e41d19d523b0a0a8c1d102a10cde7058358838f382c0e341bd837a37c20dfc1bf1bed07760ee8d9c8667360c6ce43319b06368a0eccd591ad905be6ac8d72827f04fc0b7415386fa04a61bd81298252054e0a981d983b20c161a08305867e0a1e19e81bf837e0a1e19b81dd8666074e19881d3860a04b60ee812d825a074a0fec1fd167105a60b4839e81830a1c06041c9850e0722013c287004d0bae14382ea886b0a1c1cf437d850e0df21bdc28706f504a6143812882a70a1c0a941d9850e07621a0c28706810cfe143833e867b0a1c19e41bf850e06fa19bc287066d0cce143833286630a1c1984305850e0c120eec28703b9074e14381d2825b0a1c09644319322263a217c9910d6910a6226842880cf1134033442b8a0e130a0dac507036905b655d87cc804f009c0b642eb804e0baa1cfc02719e107260e4839e81830304676439f818233ca096c0c102590d6e1ad902487330e64812415f9fbe057a1cacfdd072909be1378fd2871f0e3c7e9426584ca0e7a1c6c38d073d10961328f8680033c0400043879e020e1a1d8ceff070d0ebe7678ee6875b3b3477343719d9e3ba2005c00b1d6507ae1b881ea86f30dc41bc436b86d60de21d5ce031c350ea67008e1a874f380c70e43a59c0238720bfcdaf02fd00860108d9483af00846c9416d82da075a0e5c1cb03ad0bae0b682ea8747072c17540c18182334a0dccc0b03710e8660681b884e3302c138439b981a09c2135c26b1fa108fe11f839a873f08fc7c4439d847e3e0a0f6c1ed1efd0e6e0f68f848183030465d40278182009a1add01306b50e66808835a866b403c19a415f9fd6057a1cacfe902bd058e7f2816284df3e6c137438f9f3209ba132cf3504c90e36799826480033c5c00043879e2a00020f9cf1303e50e1678881f283e33c3c0f843839e1a07c20f7cf0b03dd0dfe78481ee86fb0df476c437b86f63afa1bec37b1d7504a60948eaa86f704a4753400b9d22002a0aece8d02b9056e744815a82af3a1c0ab415386f6054a0a8ce8302a504a6094815086f704a474241eb9cba07aa1bcce5b03d5) (ReplayFast.packedGroup 6 0x11400ecb2f003b062c00ec24f003b04d400ec3f3003b137c00ec421003b0d3c00ec04f003b0074076cb4d01db0f54076c3fb01db04e4076c0ed04cf260414e4241966e0906107824196660906059818e834310a418540dd966e037610780dd831e037605e80dd83762cba043c3c10209009e40280279afe009e00f802794a6009e59c80279666009e0b980279aaa009e01280278852009e50a80278616009e0b380279a5a009e1bd8027804e021e0f080879abe021e6bd80879b1e021e23d80878166021e0c7808784be021e022808782ca021e7c580879686021e0eb80879a02021e59880879446021e7e58087943e021e78280879682021e7f080879592021e52880879c0e021e5278087949a021e804808784f2021e73f8087999e021e80f80879c3e021e1078087842a021e6d88087966e021e7228087818e021e6f6808782fe021e352808788c6021e0bc80878752021e5a58087864e021e67380879eb2021e1ea808787f6021e085808781fa021e4b8808792ee021e1b5808784c2021e1cc8087886a021e1c880878212021e65b80879d72021e7bc8087861a021e0fb808787e6021e1ca80878512021e79380878182021e104808784ce021e2808087849e021e0ef8087827e021e6b380878316021e04e80879aba021e0b7808783b2021e6ba8087965e021e75180879b0e021e6c680878662021e31b80878016021e6d380879b56021e0e0808787da021e0978087838a021e19c80879bf6021e6fa80878ee6021e3b2808793d6021e1fb80878e82021e6fe80879c32021e70980879c1e021e6cb80878542021e1b3808786ba021e1ab80878666021e484808786ee021e0f3808786ea021e0de80879da6021e0ae808782b6021e0ab8087838e021e1d680879d62021e75780879d5a021e0a880879d92021e76280879dc6021e1c382ba80e30334038c0dd08e1012e39b804b8e8204da00fcad7003f2ce400fc429003f007c025cb4b00972ccc025ca1f0097288c025c30b009711ec025c16700970594025c14f00970584025c30d009702cc025c04b00e32cdc038c20f00e30abc038c08700e3203c0d0404b8402012e104804b9686012e059804b9682012e56e804b803a012e240804b87f6012e10d804b8212012e0ff804b83ee012e288804b901e012e223804b888a012e598804b8342012e23f804b8422012e109804b8c6e012e127804b8696012e597804b8316012e191804b80e2096200ecb31003b2d0400ec28d003b253c00ec427003b118c00ecb3f003b2cbc00ec3eb003b0e2400ec315003b015c00ec085003b00dc00ec36f003b090400ec103003b0074025c0290095109e598842788c60a9a136c3c104d90ece1e083b384fe0ece2af8130834306ac0d0c1f90343026c0d0c07103410b6635382d88343109c0d0c3b3034110a659c842985ba2d2a14fc187053f060c14fcb2f053f18dc14fc29f054d0f2e2038130876710a42a642ed96820bb647f83ca834b084c1764009832a002600481a486f711bc61942bb83a20aee77082bb9dfa0aee1c282bb867a0aee76e82bb9df20dea00fc01f05770aec1d9cb390767080c186434996720d26101830c85b3047c16cc69f05b305240994051830e01460c1805180a203a215dcb3907710a7e4168414848b12ec147412d910e0efa00fcb33003f007c096c12d048b0a7c12241738e3e05ce2268172853f2ce414fca51053f2cd414fca53053f285414fc7af053f0c2c14fc47b053f059c14fc165053f2cc414fc0b3053f0bec14fc173053f2cfc14fc0e9053f06ec14fc29b053f0c3414fc085053f2cbc14fc525053f147c1144245825a091600f82459666091659c8245848a0c2a126c08501d1091650a824582ca09161d98b42825b2ce41de401f88ea007e528801f966a007e59c801f9666007e23e801f88f6007e185801f82ce007e598801f82ca007e5a1801f8166007e0c7801f841e007e59b801f8426007e12f801f808a007e529801f82e6007e7c5801f82c2007e0a7801f949a007e7f0801fa012007e13c801f9cfe007e80f801f951e007e1ea801f87f6007e5a5801f864e007e130801f8732007e186801f872a007e3d8801f8402007e14d801f9682007e1c8801f803e04b60dd812d81d204b6143812d882e04b6597812d810a04b60a6812d8ee604b60c5812d849e04b609a812d87e604b626f812d884204b61a4812d888e04b615d8130803f2cc400fca53003f294400fcb35003f02cc00fc173003f1ec400fc29b003f2d0400fc391003f36c400fcb4b003f063c00fc20f003f2cdc00fc215003f097c00fc045003f293c00fca23003f2b2400fc01f025b031c096c179025b2084096c977025b0fb4096c3f3025b0214096c24f025b027416c40c789060faa059cb31016702ec059c0bd01670f9c028c637165d007e722801f943e007e5a0801f8722007e793801f9446007e7e5801f9e0a007e564801f9696007e547801f9eb2007e53f801f97be007e598801f9a5a007e680801f94a2007e703801f966a007e527801f949a007e6bf801f999e007e201801f8166007e126801f8ee6007e3b2801f8f16007e3c6801f845a007e0bc801f8d4a007e063801f9b2e007e6aa801f87ce007e0a6801f92ee007e07e801f99ce007e65b801f8176007e7bc801f87e6007e0fb801f9d72007e12f801f831e)))) (q (q (ReplayFast.packedGroup 6 0x59400ecb43003b01bc00ec01d004f2cd41e2401d803a009e01380dd884a037603780dd9666037606f80dd9662037659c80dd82ca03765a180dd95ae037611e80dd95b603760b380dd816603760b980dd861a037610480dd841a037659780dd81ba03f659880fd882e03f611e80fd905a03f617a80fd8fde03f60fc80fd84ba03f60c5848a81bf0ee459c40b5968602d61ff80b597de0fea037c06f016b2cd4407406f967201be212806f82ca01be013806f966201be5a1806f82ce01be0c8806f85fa01be5f7806f87f601be484806f91f601be599806f942a01be10e806f803a01be156806f861a01be104806f854601be50f806f968201be50d806f944601be505806f82c201be0a7806f816601be5a5806f816a01be042806f8c6e01be3c6806f8f2201be03780df844e037e3fd80df8216037e59b80df81be03f607e810f8d7a043e150810f909a043e20c810f8a02043e1f9810f8a5e043e246810f92ee043e189810f83f2043e0bc810f81da043e10a810f916e043e201810f95920efa085cb2f02172d2c085cb410217032c085c10b021f0974087c1f9021f062c087c219021f093c087c1ff021f0fcc087c52f021f1544087c553021f1114087c449021f0c4c087c569021f04d4087c131021f03b4087c321021f0164087c36f021f00dc087c103021f0d3c21f410b9696042e29d810b849e1232065c2170195037e31b80df965e037e04280df9696037e59b80df81be042e07e810b853a042e427810b9302042e20d810b87e6042e10a810b83f2042e0d5810b8a76042e0c0824e81fb2cbc07ec60f01fb1d8407ec31301fb0f0c07ec52f01fb051407ec7c301fb0fe407ec24f01fb17a407ec32301fb062c01940df966e037e5a580df909a037e20c80df8836037e28080df842a037e24681f8819706040d5406f969601be155806f8aaa01be223806f888a01be0ff806f88d601be232806f8a2201be03780cb8a7a15fa05acb4b016b009c05acb39016b109405ac165016b2d0c05acb33016b059c05ac0b3016b064405ac2fd016b2fbc05ac3fb016b242405ac8fb016b286c05aca0b016b007405ac2ad016b0c3405ac209016b0fac05ac0b9016b043c05ac0cb016b05c405ac227016b123c05ac78b016b02d406fc10b01bf25dc06fc0fd01bf042406fc3f301bf140406fc25101bf0f0c06fcbcb01bf27b406fc0df023f052c11040b587d602d605a811f8196047e087811f8172047e5a5811f9662047e099811f81f2047e0a3811f95ba047e416811f966e047e0db811f9582047e217811f8862047e358811f931a047e223811e891f1fec247c3ed091f1c8c247c173091f06ac247c53b091512360ff848d8ac614ba245cb4b09171554245c211065905c65a58171855605c62aa817192ee05c60b8846a85fb2ce417ec42505fb059c17ec16505fb2d0c17ec19105fb0f544a742ad96720ef2128ca0b04a3286c128c22704a303b4128c3ed04a3183c128c8b104a30fdc11040b987ce02e605c83ea8323009c0c8cb39032310940c8c16503232d0c0c8c167032300740c8cb3303230ab40c8cad7032308f40c8c3b9032108360dd8b3083232ce40c8c30d032308240c8cb3103232cfc0c8c4b5032306ec0c8c3c503232cbc0c8cb3503230644106c20d04a10ab659882ad967e0ab61f482ad82ce0ab650f82ad942a0ab651182ad96820ab625a82ad890e0ab61c482ad965e0ab629382ad8a5e0ab638f82ad8c6e0ab615382ad84120ab617c82ad87da0ab61f382ad8cee0ab633c82ad966a0ab65a582ad855a0bf62aa857e855b14f4156c53b055b0bf4156c24f055b20b4156cb37055b0b64156c1db0559029e053848b88ba122e09a848b842209fa235c44708d71114235428f896a0a3a212c47d16950e7e765839f9dc60e7e77d839f870a0e7e1c3839f9e620e7e212839f873e122e1c7848b9d5a122e7ca848b82ae122e1ce848b86ea122e797848b86ae122e1c1848b9c1e122e77b848b9bea122e76f848b8382122e762848b9b42122e75c848b9d6e122e45381ac8443286c110c47904430884245c763169d12267948489843a3c9a039c0730201121e59f8487896a06421e5c4130795121675c8485974a3ada241cea309070c94752447f82f21002226c059089b185c226c44d01fd11f659c847585ba0c2a238c2d3061511be674846f8d4a339a214c37508533684214c42906ad113e6f5844f842a37b2214c44f1c1d0dee3b08a9a86ab3de41aacf7b06a3111c1a8c4450261036665a80d981b232da1a5ceed06972eac775427184e20d2e2f281b886932cd41a4c18304b90bb65a082ed8c760bb2146cea3051b222c75242799dda09e6775827986a609e61a38b4c84cf156413f42419ad209060ca8d6683430f2459f41398e462cca076cbdb0ec1013e0fd8354804f2ce4013c155004f0c2c013c3bd1671007600e8027901e2cd200ec01d004f10a41a4401f9dda007e1a88eea803b2ce400ec1a1003b055400ec167003b007c00ec241003b2ce400ec1a1003b059400ecb43003b055400ecb31003b058400ec14f003b059c00ec027003b007c00eca4d003b294c00ec429003b2d2c00ecb33003b0c3400ec173003b02cc00ec209003b080400ec29b003b105c00ec287003b03a400ec25f003b063c00ec1bb003b2d0400ec773003b1d9400ec14d003b) (ReplayFast.packedGroup 6 0x2cdc039ce4500e70d9c039c46f00e70dac039c37700e70ee4039c00b00e70574039c28900e73ac4039c1df00e70e5c039cd7100e7361c039cda700e70ce4039cdf900e7384c039c35d00e7079c039c15b00e73abc039cecb00e70dc4039c0e700e72cbc039c71f00e718dc039c3ed00e71dcc039cd9700e73684039c1c100e737d4039ce0f00e70d5c039c37500e7055c039cead00e73b1c039cee500e70e1c039c07301df1d84077c12301df3ae4077c23f01df0544077c1c701df06f4077c33301df0764077c13f01df03640604073968601ce02c80738c2e01ce59f807387c201ce03980fe81cf2d04073c28d01cf387c073c24101cf0dbc073cd7f01cf363c073cd2b01cf05dc073c37d01cf35d4073cd8b01cf36ac073c33b01cf113c073cdfd01cf385c073c36701cf3914073c37701cf0574073ceb101cf0084073c3ab01cf0dac073c00b01cf369c073c33901cf37e4073ce1301cf0d74073c1e701cf056c073ceaf01cf3b2c073c37101cf2d2c073c2dd01cf3c9c073cb4301cf098c073cf8d01cf3c14073c2f501cf0bbc073c04d01cf015c073cb3f01cf3b44073c1e101cf007c073c27901cf034c073c43b01cf0b1c073c3f301cf01ec073c1b101cf084c073c5a101cf0a0c073c1b501cf10ac073c19501cf00e4073c095035d01c650a8071884a01c66d88071941601c650d8071848201c61b78071963e01c65908071969601c620d80719afe01c66c78071968601c60b280719a5601c60bb807186fa01c66ba80719b1601c66d58071867601c60108071841201c6189807195a601c680f8071a01201c60fa8071864e01c61cc80719fc201c61308071872a01c650f8071968201c61c580719e4e01c613180719cfe01c67c68071958a01c614680719e0a01c65118071835a01c609b8071840a01c66d28071867201c66ff8071874e01c640b8071901e01c64028071966a01c670380719c3e01c670b807185ba01c6227807186ce01c61858071833601c66fc807183d601c615a8071966201c668080719c2601c60058071966e01c6722807186ba01c62378071825e01c61bb807183ce01c61dc80718c6e01c6319807182ba01c60ad8071851201c659780719d6201c6757807183be01c617a807185de01c67658071872e01c602c807180ae01c61b880719ae201c63b08071967e01c676880719b0e01c60d3807181b601c603880e783c2039e77680e781ce03be07783d0884b2c7c212cb21084b2d2c212cb43084b059416d441b9686106e101841982ca0b6a20ac8a71d6d100e49e8403928e04ca1ffc94f07ff05945a1419789da065a1fcc40707f310b40b543d996860f6609883d980f60f6620983d885eb2d0c17acb4105eb0eec17a4197849e065e0cb83f984220a021efcb3107bf11b423f428d89060a361468b2e877f3e541c743738de20c22095cdeb025737b4095c12b06e71efc59b41e38ee6078e0f18b368587080c16140b186e602c617b80b186da02c659780b1810a02c612680b1911602c608f80b182460fd2025cb3700971d84025c1a7009701bc025c3ed0097102c025c0b10097012c5a7439f9fc20e7e1308394860b3ae4182c8a31d6d02ae21980aa85eb101c0b542cd8c7e2cca15dc7eb03550ab629482ad8a4e0ab6272824e8153011c054427584ea0ab659882ad88da0f9a07dcb4301f70fac07dc0b901f50a8e02b82cc847f0ab411fc2f50575078617a81e1855a0e7a094c2f5047d018e151806380c604a20e9c2a303a7018c182417f854605fe03181d2804300840bf40c180c603020e4c063039105be151816e82ef05dc0f043b980c610d20a9c2a302a7018c0a9438d85ea0e32132c2f504c909be156826e83b30a8c0ec438f855a0e3a135c2ad04d50e7617a839c83db0bd40f641dd80c6077615181dc872f0a8c6ae437d8546357a012c0251af50dbe0128d78869f1c7459a40fb87aa03ee07d834f87fe0d3e4a38438869713a419fc209082d0cb6598832d82f2101209dc2bf027702dc09d431d8ede0c763b28b4e846b2cfc11ac61708e502a6054823486372cdc18dc40906372f8c20543178b0204d2187c37f061f07bc175c2fd067d0b0e25b852683af0b040ebc2c303af0df459a41cb95562b6a010c0250043075c010cd7f004300840e5cd6703972e4c6b4417780c605de17581779a0605de680817782ee072a17ecf0305fb0d2c78242f59eae0bd67ac82f585ea0bf64ab8b4285eb3d5c17ac3e31eb10ab67e682ad84563f2a012c0250547354c151c1391aa9018e61a806380c60a8e59f82a38c3e30ca031cc3500c7018c61940219af200820e5c43503950a3618b828d851a2cfa066ca0b019b11e4066c2050199094638f8760814f084c12840a1814e028622e80a1814209ea150cea305430c7475242598636089e0c582588013089c004c00905010a7e1c9829f872e0f52128c0cf04fd08f617880b48443076c59b40cd819a0fb210cc32d169506de5978191862a00c20b8c3df02e30314187414b828a093a08fca1b023f04bc08fc71b08f1043e042836c8217060407ec21104a5037e59980df882a037e5eb841081bb2ccc06ec41701bb104406ec72301bb0214018406f8f0e01be116806f8ede01be3b2806f8ec201be3a08b4e804f0a7c598401d803a009e59c80278406009e18683bc803b2ce400ec425003b)) (q (ReplayFast.packedGroup 6 0xc24023c30d008f2cdc023c167008f0b04023c04700930fec024cadd009325dc024c2cb055500ce0098033969600ce2aa803385ba00ce50a8033943e00ce5a08033944600ce50d8033941600ce01980498782012613d804984fe01260ca8049842601261088049841e01260988049966e01260a4804987a60126029804985ba01260cb8049849e012611a8049967e012630b804993ee011e38f80478ec2011e43680478412011e3c7804788f6011e184804782ce09d2019cb4b00671554019c2dd00672854019ca0b0067286c019ca230067287c019cb4100670044019c01300670124019c46b00671c7c019c08100670224019c42d0067022c019c08d00672d0c019c1ff006700cc023c501008f18dc023c093008f065c023c24f008f0504023c009008f0514023c281008f11e4023c04701430aa4050c0a1014b2cfc052c28f014b0824052ca9d014b2a6c052ca89014b1d84052c3ed014b0fec052c3fd014b0fdc052c60b014b1844052c6e3014b03ac18e40a19686028630b80a1816a02861e180a18ec202860b380a18de2069a049cb4301271c7c049cb41012712bc049c53b012715fc049c81301272a74049ca9b01270fa4049c3fb01270ff4049cb3f0127059c049c39101270a5c049c6170127039c049c2c301270824049cb37012702c43b040499696012616e80498092024e5a580938aaa024e1e0809384fe024e10980938422024e0988093814a024e1e98053895e014e29d857e80930aac024c2cb00932d2c024c58300932b745494033966200ce0aa813a80272d2c009c55500270b74009ca1f00272d04009ca2300272cbc009c1af002702f4009c03300271074009c0a500270aac009c4ff002713f4009c21100270604009c44100270324009c2810027034c009c0d500270f04009c0490027011c009c0890027024c009c0350027014c009cb4d002701f40094033965e00ce40b8033817a00ce5118033943e00ce5a08033835e00ce5a580338aaa00ce16e803384ca00ce245803383fe00ce10c8033850200ce13f803389fe00ce27e8033830200ce0d18033809200ce023803381a600ce01a803380a600ce5a6803380fa00ce01980a1864202861e080a181420a4e046801284cb02f4132ca1f04cb2d04132c48704cb1554132c2dd04cb0044132c08b04cb0324132c3c104cb11ac132c27f04cb084c132c13104cb0f4c132c10504cb059c132c2f10169032616580c98022032650f80c99682032629e80c9864203261ee80c98192099654982658b4e2b7211ac389046b12d429742278762089e77d8227870a089e79882279dee089e1c182279e5e089e13282279de6089e1bf82279e5a089e094822784de089e7ca81e19f2e07867c581e184c607b20cbc555032f080c0cbc4b7032f065c29641df86420322044c08903bf023c155401180222a620e7cf91036b09ac7ed4019965e00661d0801980320e6a068ccb501a3034465b41b183be0e5a0d7c4af035f14ec0b541ad82aa06b60b383ea81072d0c041c38b0107104c0e740818106020604082aa834f0824184416b8646089a0a0c21102832d2c0a0c5550283122c0a0c08b014904e61e78139846a048e1928b2e81df3664077c7731b2d039e15a829281573cc4055c26501570e741df4071882a3ae2016cb31005b1bac14c4011952e004658f8011968600460b280119416004650d8011848200461b78011963e004659080119696004620d80119afe00466c78011942a004650f8011968200465a1801187160046511801180e2004629380119b6200460108011840e0046100801184120046297801195a6004680f8011a01200460fa8011864e00461cc80119fc200461308011872a0046793801184c6004673f80119f1a004614680119e0a0046695801182ee00461be80119aea00466c580119b56004619d8011952a004640b8011901e00464028011966a004670380119c3e00461d5801185ba00462278011861600460cd80119bfa004615a80119662004668080119c2e004659b80119c8a00461b3801188de00461b5801186ee00461dc8011801600460ae801185120046758801183be00461cb80119ae200466c380119b4e004619c80119bf20046709801186ba00460f3801182b6004675780119d9600461b8801180e600460678011842600460578011820e0046141801184fe004622d801180b20046008802d832a00b62e3802d967e00b6768802d8ec200b60b5802d83c200b609c802d8e3e00b6775802d84f200b61b1802d86be00b6016814080e701cc055cb4301570f64055c07b015501ce1fc8b4280e32c7c038cb2100e32d2c038c41b00e32b4c038d01f00e34024038c1f500e30c9c038c39900e32854038cfe100e30984038c39500e3287c038cb4100e32d0c038c38b00e32b14038ca0b00e3286c038ca2300e31094038c20900e30804038c20700e31444038c16500e301c4039c14d00e736c4039c24100e70dbc039cd7f00e7363c039cd2b00e705dc039c37d00e735d4039cd8b00e736ac039c33b00e70084039c31300e73c9c039cb4300e72d2c039c26300e739fc039cf8d00e72d04039c28d00e73c14039c81700e7203c039c80500e7333c039cb3500e7381c039ce1f00e70eac039c2dd00e7113c039c30b00e7066c039cdfd00e70ad4039cb3100e73404039ce1700e7) (q (ReplayFast.packedGroup 6 0x261668009820200261598009969600261548009933e00264d38009935200260b2800985ba0026409800981ce002616d8009861600260cd8009966e00260a28009840600261008009840e0026160800996620026599800984d600261158009858a00265058009943600265a0800985860026011800995ba0026529800994a200265278009801200ae10a802b842600ae063802b8d2e00ae0bc802b829200ae098802b882600ae15b802b876e00ae59f802b864200ae484802b91f600ae05b802b93ee00ae597802b8e3e012a004c2c30013094c004c167001300b4004c14b001300e4004c3c10013104c004c2b7001311dc004cb3f001300ac004c0b7001316f40044039902e0412004c0090ec100b60c5802d813a00b6597802d805a00e60828039878200e620983b680570b0c015c041005707fc015c3f3005714bc015c55d0057114c015c81700570414015c0ff005700ac01cc0d500730f0401cc2b700730edc01cc03900cb0c84032c4c500cb019c0324041858601061278041808208be13e822f850208be1e0822f8b8e08be209847680472d04011c2c30047286c011ca0b004708ac011c14500470b2c011cac900471204011c21b004707dc011c1ff0047114c011c43700471444011c22f004709fc011c28100470f04011c32900470654011c02304670c44119c32104670c7c119cb3f04672cbc119c14b046702dc128422f83ee08be119822f845e096e108825b8426096e10c825b84b60b6618f82f084d70514135c9a704d72b6c135c3c504d706ec135c3b504d70b2c135cb2f04d7042c135c26b05b32cfc16cc817011909ae080826b91fe09ae5a0826b858609ae13582d9819e0b6640b810484d70b64135c4e504d70c8c135c16b04d71444135c3f304d7114c13542d9849e0b6603a82d987e60b6609882d988a60b6619083b6859b0b3416cca1516650b365a582cd920e0b3659f82cd82ca0b3616e82cd902e0b3640982cd811a0b3616d82cd83360b3659782cd828a0b360dd8b308587101c161c42d08ed0ace15982c396960b0e16e82c382ca0b0e185881285670acc161c3e505872d2c161c2a90587269c161c2c105870afc161cadb05872b5c161cb3105870b2c161ca5305870b0c166c145059b0bcc166c1bb059b2cbc166c555059b2944166c10b059b15fc166c4af04310b0e5a582c382ca0b0e40982da85672ccc159c01310090ab6339825c81473bb4051ceeb0147007c051c34701470d4c051c13501470ca405142a993520aa60598b3282432d0c090cb1f07f9046e08d812182421d8214cc907167d059e0b38b32852f2cd414bc0bd06910a4e2388b3885170d141454283966e0a0e722828381de10a2114c3890451016e042805b8c6e016e02d81b684fb0a0c13ecb9d04f900be01782ae851f160410c408d87c20f2203bc2cd1681011e046804780ee011a0a5c313029708940a5c14b0a5d0a1e0b382878e3a06aa050c0a1167d09ee1eb83b684d70edc1784265905a037a126cb9704a5087631f83e6820308741ac4075849e01d610c807580ea0fca03fced300ff1214768403382b200ce433803385be0c2a015c059005700cc015c07f005700ac07f407f80b201fe019807f81fe01fe03f834281870934061c0c3020302bc080c3c1020301ec080424d81fe0936083824d819e01ea11bc08f06d908d616c823585a60aca106c2e70279082620e820987e608262ae8316835f0514106406f8f1601ba0afc26b02bd00960128d90831b00946c7417782ee0df20b3c73102cf2cbc0b3c18d02cf1cb459a415982b2059e59881678de6059e0b38b38823f047c59940cd819a2cca0d3c287166502d605a8b4a81cf039c59c404980922cd2085c10b1669032e0658b34816f187422640b3816e02ca0d1c1450499066659b819985aa06662c282b0813f010404fc09f0269029676d80a59dba02960528ed2816b0b8c05a419787e6065e5ce83f081273b14049cec101273b7c049cedb01273bf4049418792de08da0b8c63907cd05a6146816986562d020a2c3a3028b082459c413b963e04ee09d81459672204a09dc3e5027704ec0a2c469028b204c0a2c30b028b0b745a5413b94a604ee1f1813b88b204ee2d9813b8276051617981458902051610d814583ee05061658adc827711a409dcb4b01d7204c16d40c99bd6032610a8dec816b15540ff40b1910205c204ac095016312cc15640ab89da02ae26f8246814b3b44052c4850679024e77c809383e6024e040809281430fd4050cbed07a1024e1cf80938912024e79780aa8117287c56d4089823a0f42041c1f3010702ac041cf2f01030e0c040c1f101030bf477940538306014e0c3805382d22cba024c21304a5011e0178130806701640804013802600ce59a880e8027004c019c71f00672d2c019c55500670b74019ca1f00672d04019ca1b0067282c019c033008f14f4023c3dd008f020c023c57f008f12dc023c4b5008f12bc023c4a7008f2cfc023c617008f0124023c281008f0024023c199008f011c029c86d00a7082420c40499696012616e80498022012610880498916012609a8049859601262c0804995262b72023cb4b008f1554023c57f008f12d4023cb3f008f253c023c617008f12dc023c313008f1c7c023c2dd008f0044023c37b008f21b4023c209008f2a4c023c1fd008f) (ReplayFast.packedGroup 6 0x91e1c0832881870164061419380ae064a0fac24f03eb091c0fac4dd065d041608281f483a30c9c0fa41238682048e0f88123873a048e7ca812383a2048a058cb2f01631c7c05841c59b4a0712175cd7102750b465558ad8859b0d04166425584aa2cd213ec475167106460c88b4083db014459941d19f2207460f781ec819f033c13e40a583a2029207ecb3501fb05f407e42bf8b8e0afe2e9846a820b04145a541559026055659a81559672055615f815582aa0b4623e8b4a859b07c4166c281059b3e54166c12903df089c0f7c2eb03dd0aa61a882a98006061a090c10102430e4c0904009801226e2150c24f054304d4150c4a90a510a36168857e83230644597426f859a09ba140c2cd071d07be0f782a8838b0a840e24025804a0a3212dc2a1051904ee09d8d8c839f073c6c642518276362a0b7c1cf1b1504fe09f816e83e707cc12841f183e2096a0e2c1c505010a3619d82808387070c146430386720a32104c2091695037614580dc80eb01d45a541a192aa0682173c4751671065e0cb8b4a834b069459a427180f6021a135ce0f04d7361c173406f9dc601be0378ed283370e14128415d82ba09aa041cedb010502061388b2e80cf0204033c19b00cd0ab616f833284cf0ab413540d781ae099a17ec80f166900061c3800180020bf617e8efa85cf36840da406784b6019e154806685172ccc145c41105172f1c20b41a1851606864a781a0855b0ddc0ae428980ba0a220ecc54104b9055e09f815782ae07660ec82ad855a0b9e19982e79d8e0b9a0c8c05703210a261e98086824f0a2409342ed96820bb650f82ec85cf0b9c13f41b183620762173c2e702a1010659f804187a2010602083ee85eb072417ac28905eb049c17acd7105eb361c17acda105eb0cc417acd9905eb076417ac82d05eb04fc17acce9018101065e18041808200c20edc1db02690bc61aa82f18006027213ec21304f90b9e0de81c683ab049c0eac28903ab0754173cd0305cf11bc060414b82962cca171c38304b50b7e09f81d881d72b74075c0eb07f50ace1918030829708b40a5423f966608fe0a2823f847e0cfa141c15705070ab4141cec704fd00562ae8218801f2cbc007c39b001f0e84007c00f002b00545a6427f83a209fe770827f814a020e77e80838002020a11fcbcd07d9089e1bf82a8820b041419341c183ce056e0ad827e821b08fc086c1d1021b01fc086cee1021906d60e082b28363030409f415f82ae0ab2047c08f19cd048e0af812384c206d2064c0c90505029609180a4824f049c0d8402b8056089a11fc123047f00ac11f40638192018e09380638246018a0e9c0c903a7049c0e9417f824e05fa09fc127027d054e09181538192054e093815285b3048c19e42cd80560e320e8c12303a1077609381dc8017048c00541bd819206f2010c021059b03241d442b781920ade01083a4856703246fa42ad82463ab2154c02b1e5900960128da8827704ec6bb42a1804a36aa146c0c91bf10a060648dfc84ff048c757426b82463ac212dc02b1e5d09460158f30839f04ec6ba41159d7204564558eb6821b3bf40e7408f99d2023e08a808e81d704340754233808608ce02282b0845f02bc1a1421d871602aa0e7cedb010700ac041419b86820c3a041cef901050636599818d834e0636554820482ef2cc40bbc63f080105a650a816996462b6a0a5cb33029704bc0a5cbcd082d008601280219b620082012c13b004b00940a5cd7502970634095c19f1afd032609580c981922cd2091c16902472cfc091c28d0247048c5a0413b82ee049e696812782b234aa091c30302470a845974105873e0e62063ca0b018d03ae0848132818f2aa456d406580ca0c1a04ecf79013b061c7bd408f8d5e2cda037cecb00df3b8c037cee500df3b44037c4851d89019e1ce806783da019e7ca81ce80cb0cd4810404b81760ab2020c88b024500e626e803989c604d2016c21d166100ae794802b82023c9a011c7af01d100260048023901e2cd2004c9a700130594004cb4b00130024011c4590047008c015c02d005708ac015cadb00570b2c015c0390057142c015c02b00830bcc1f9403982ca03aa016c165005b2d2c016c02d0073204c16d402d82ca00b6154802d969600b6004802d88ce00b61f0802d967e00b6011802d827600b647d802d921200b647f802d88c200b61e6802d87ae00b622c802d934e00b64d4802d828a00b6101802d93ee00b60168039857e00e615a8039966e00e60258039965e00e6020803995b600e61e28039859600e2020c2f700832ccc020c04100cb059c032c71d00cb094c032c21300cb04c4032c08f0071010617b8041840e0106100804196820106020806580b2019630e806588ba041a020cb330083286c020ca0b00830bdc020c2f300830ad4020c2bf0083080c020c20700830804020c14500832d04020c0ed00831d84020c8170083203c020c19500831174020c039008309f4020c10700830b2c020c04d0081012e598804b9666012e38f804b8376012e153804b8c6e012e30b804b87da012e50d804b8d2e01ba01cc2f300732d0401cc10b007300e41f94041966e01065988041842a01061098041818e010609880418d4a010622181268073144401cc16b049d00b60b2802d969600ae409802b85ba0c2a011c2c10047204c23a4009900a))))) (q (q (q (ReplayFast.packedGroup 6 0xd4018cb410063293c018cbf50063294c018c2c100630af4018c5b500632ce4018cb3700631eac018c40f00630144018cb4b00632a2c018ca8f00630b94018c83f006303f4018c04900630104018c3eb00630a9c018c085006305fc018c05b00632cbc018cb3f00630154018c24f006300c4025c20900970d4411e4041969601060aa8041966201065998041966a01060288041968201060bc8041904201060a48041882201061458041810a0106319804182fe010602d8041965e010659f804180aa01060928041849e010601880418082012e104804b8262012e08083ba806b294401ac155006b2cc401acb35006b2fd401aca53006b00d4025cb390097012c029cad500a72ccc029c63f00a71eac029c3eb00a7103c029c24300a70c3c029c2bd0441012e01a804b94a2012e5fa804b94a6012e599804b9672012e0aa804b9662012e59a804b8166012e3d5804b80a6103a01ac03500972944025c15500972cc4025cb3500972fd4025c04b02e3059c0b8c29b02e32ccc0b8c7ab02e3287c0b8c17102fb2b6c0bec2cb02fb009c0bec307166d05c65288171966a05c60258171966605c60aa8171966205c60b38171853605c63d58171828a05c60be8171830a05c65fa817182e2060e5a18183864a060e48181838202060e0fa8b4a82e30b0411d404b94a2012e59a804b809605c6160817184be05c60598b3280972944025cbf50097294c025c15500972cc4025c04b02e32cbc0b8c63902e30a9c0b8c171030702ec0c1c24d03072cdc0c1cb330307287c0c1cadb030720b406f404b82aa012e598804b966a012e05e804b849a012e59b804b9666012e50f804b8c7e012e56d804b87d6012e41680de806b294401ac155006b2cc401acb35006b2fd401aca53006b00d4025cb2f0097060c025cb330097287c025c63f009700b4025c3eb009702ec025c04b03a709340e9cb3703a720540e9cb3903a7075c0e9cadb03a720b406f40619662018603081d380aa074e59f81d3965e074e4a0845683870c0c0e1c1c303a736cc0e9c0ef1b4104b6598812d88da04b609681d39662074e31c83de8313040c0c4cb87020d05fe0aa817f966205fe59a817f810a05fe31b817f965e05fe05e817f80aa062209dc14502771eac18440e59666039638b80e482470094091c3b90247049c091c0c1024704fc091c13b02473694091c30302473864091c17f02473624091cda1024706d4091ce1502470da4091c37702470574091c2b702470de4091c00b02470ccc091c1bd02473844091c3650247079c091c15b02473b2c091c371024701bc091c26b02470794091c17f02470ccc091c1bd0247071c091c1d302470c6470f40af968602be13180af9f1a048a034c069015f01b4057c0af010d0ce650f833980e62d0203cc80f02a900ee01b803b80f200ea144c813061506a61e981a98aa615fa0b5c4b102d5046609e811980f606a2089c1130233046412042879d8e0a1a0d4c1a9167d023e078808e842b0b2c56e41b3966a06ce10a81b2806300c4597402380462cca05fc0bf166909361268b3480d701ac14441d583920752047c0f3011d0cde10d80a6862f1ebc599408f811e0c5e18b8b30866b2ccc19ac7af05350ace4ab82b387c62d0a156c35d055b0d94156ce1f055b383c156c319055b0acc0da426b827e09ae13582ac8663083c1d9432b97921d82193cb39064f0b74186414182820072017c03d005d085e05f8217849a085e10b83278a82093a114c22916810c9659883258c7e03ea055cb31015718fc1f340958156025604a832e86472cd4191c253064702fc191ca5304710c7e0098ad6863b24f418ec94707bd0c5e674831788a2339a189cb3906270594073412d929604b205fc253017f2e6c0d54031864200c605f803081073b24041cec101073b8c04142879dc20a1e76f828780fe3b02141c40d0b7108d611a8b3684870554121cb3104872cd4121c0b30487014412e422190422cda0e2cb37038b11bc0e2c0ef02ad014e59a80539666014e02981c5943e071612681c5850e2cda03bc4e700ed06fe20f813081272cfc049ced1012701c404941b1877206c609381b184a206c66d281b1860606c66b881b19b0e06c66d081b1836a06c670a81b186ca06c670881b1837a06c606c81b082af39140abc3b902af049c0abc25102af07140abcda502af0c0c0abce1902af35c40abcd8702af36840abc1b502af38540abc36902af0ddc0abc15d02af0adc0abc37902af002c0abce0f02af0d940abc1e702af056c0abcecb02af0dc40abc06f02af387c0abc0d902af03240abc0c102ad052e0df814b9666052e10281178296045e08b8242805700ac082414194a605062d1814080e72d0c039c38b00e507960a881e583ca0a0a027c221009d0aee15d8b30862303c419642bb82f20faa126c24d04b90a1e187828790462b6a0b8c171166109ce0b3827381760aea111cb2f044702f414341e384e62cc201acb31006b18e41114017965e005e02a8017802e00d2027c1e3009d0c3e599830f943e0c3e31f841084431dcc110406f9d9601ba183cb39060f0ad400e4023942a008a178cb4b05e30414178c2f104fd06c60d8833285673684159c2df1b110626597818983120aca0edc1e303b50ab61ab82ad866e0ab670f82ad837a0ab618c82ac81632cbc058c63b0161) (ReplayFast.packedGroup 6 0x4024006c2fd001b0c1c006cb37001b3914006cb4b001b0414006c289001b03bc006c297001b0ddc006c0c1001b06c4006c1b5001b0574006c29b001b079c006c333001b056c006c1bd001b01bc006cecb001b3844006c371001b0d5c006c001001b0dd4006c15f001b0a1c006cefd001b066c006c80f001b381c006c1c5001b071c006cf79001b3dec006c223001b0544006c447001b112c006c22f001b0294006cef9001b00ac006c2e3001b09e4006c281001b0354006cf95001b041c006c129001b0134006c00d0037006c066c227019b06e4066ceb702a5029e04e82fc80f72b5c03dc2cf00f7201403dc0a700f701ec00940a780a60a9203dc2cf00f7204c03dce7f00f70c4403dc80500f7387c03dcdb100f735fc03dcad700f7286c03dca0b00f7090403dc16f00f7096c03dc80f00f7381c03dce1700f70d9c03dc81700f7333c03dc0d900f7072403dc12700f735c403dcd8700f7369c03dc30300f7384c03dc35d00f707a403dc15d00f70adc03dc1eb00f7002c03dc16500f72cd403dc14500f708e403dc20700f7080403dc22b00f72d0403dc38b00f70c6403dc0cd00f72cbc03dc08d00f73b4403dc3af00f7402403dcbdf00f73c1403dd01f00f70bcc03dc2b500f72cdc03dce4500f7032403dc28900f703bc03dc1e700f7057c03dc0c100f7056c03dc28700f70a6c03dc06f00f70ccc03dc1bd00f7071c03dc15100f7029403dc0d300f70acc03dca9f00f7086c03dc0a700f701ec08dc34d0055034e78280d39682034e80f80d3858e034e06a80d381a6046e13c802a819b0594066cbdf019b0734066c71f019b1d84066c2a5019b033408dc0530237046c18ec2b5063b2a7c18ecb37063b0acc18ec2df063b01a418ec2bd063b0ce45a5431982ca0c665a0831980b20c66061831980be0c66203831986320c76597831d8c2e0c7659f831d87c20c761618b4a86332d0418cc0bd06330bdc18cc45d03110c4610182ce854f074c153430f8b0a0c3e119824e82972ccc0a5c1d302950b3e4098b3881ff015c07fc2cf01fd0bd60e9817c85d32b2420542cd82b20102137c20104df0b8418441f195b207c65fa8ada83970b440e5cbf5039507be0c181d683c307c40f0c1ef03c1088e7bd82239ef2088e2228b4a80c301845a5402b80562d2a104c71f0445078609481e080bb2d0c02ec27100bb01741ec4187830e08220f0c2cd03c3078413742e596660b9638e81f485bf2aac56e411783a6045a16bcb3305af2854121412d966a04b612b812d83f204b65b1812d84862cba091c1cd165d0146028812280f301e4096426b80a209aa025c33500950ab602882ac815701e405542bd80f20c7215dc451009501de03b804a854f01e415d41e380f2078a0d8c05103610a7603c832c838b01440e2c1c50095055e0288156846b08d402541ed83da012a14dc05105bd04fe028813e824f0144093429780a20bd2016c079005905de03c8176852b01e41ef427580f209d2145c07906590a26237804a817301e405c41bb8376012a0d7c079035d093622a804a848b118c025406380a2018a0a9c05102a5077602881dc848706ec025417982f2012a071c0e3009508f603c82a684770a540254221853a012a0fac29b009503e603c80f883cb01e420241d780f210020e9c63f0095073631b804a837f1b8c02541b78de2012a0c8cbcf00950616353804a83071a8c025417f80f20b5a0bec07907d505c603c83e682ab01e40aac0f306210496025812582b20dca07ec04b01fb2ccc07eca1701fb18fc07440fb90260c9a04ec2c1063d02560258095810a025631f819080c3098c030c09d1685002600483fa80b716e402dc283037d014e0b2828880a301e4680404b80f22cc2020c2d3051100d603c8035966200d615a8035966600d61a7829a80632cd4018c2b500630ba4018cb6304a9009e40b80279666009e01a80279682009e528802782aa009e5988027966a009e527802797ea009e01880278082009e40980279672009e15a8027966e009e02580278166009e028802782ca009e17f802780a6009e56d8027804e016e02d806180c20256231809587fe0256213809587d6025659f8095810a06da02dca5100b72cd402dc15500b72cc402dcb3300b7012c02dc0b300b7294c02dc81300b7010402dcb3900b70ad402dc05100b7059402dc2ff00b7014c02dcb3700b700c402dcbf500b72b6c02dc02700b72d2c02dc03500b72d0402dc3d500b7040402dc0fd00b7025402dc2fb00b72cfc02dc05b01f70fac07dc82d01f71ebc208405394a2014e59a80538166014e01a80539682014e5fa805394a6014e1158053942a014e1228053967e014e4a7805387aa014e08080539696014e07e809480a3204c028cb3900a3080c028cb4b00a30b74184404b9026012e5a5804b9672012e5a1804b82ca012e10182da8083204c020ca5100830554020cb3100832ccc020ca5300832cd4020c29700832cbc020c637008300c4020cbf500832ce4020c01d00830b2c020c203008308ec020cb43008305a4020cadb008302cc020c0fb008308ac020c25f00830404020c1cd0a4d00c6599803194a200c6529803195aa00c60188041848601060a280418f560102024cb3900930b541864041864e2d2a018ca5100630554018cb3100632cd4018cb33006302cc018cad50063)) (q (ReplayFast.packedGroup 6 0xc0c021ce1300870d74021c1e70087056c021cec70087333c021c0d900870304021c29b0087059c021c0250087385c021c02100870de4021c00b00870d9c021c37700870574021c07f008701bc021c00100872854021d01f0087060c021d00900872ce4021c01b00873c14021c0f7008703c4021c06100870014021c155008708f4021c17d0087009c021cb2f0087108c021c78f008735fc021c68300870ccc021c16d008706f4021c1b30087071c021c0db00870544021c76100870164021c2ef00873e2c021c10d020900d659a803584a600d605d803583de00d60e68035817a2cba016cb1d0171006e599801b803600b64098b388037010c00dcb350037022c00dc2c1003702ac00dc2cd003700b400dc0f3003703c400dc04300372cd400dc08b00370b0400dc0ab00370b3400dc2a70037083c00dc049003700d400dc1d3003702ec00dc1f90037150c00dc5410037038c00dc2350037006c027c23f009f287402740e383a6038e02180e3966a038e04580e38582038e05580e3859a05f2055c04301572cd4055c08b01570b04055c813015703cc055c0f101572cdc055c2a701570564055c27d1695022e0d6808b9686022e0458b1e8093010c024cb35009306b4024cb43009303c4024c0f300930b04024c0eb0093038c0554043808601260cf804980922d2a0cfc035033f074c0cfca1f033f051407440eb902603ae16980eb85720c32024c813009306b4024cb43009303c4024c0f300930b74024c04901d70494055c2a7166d010e0d680439686010e50f83c4806b00d4021c2dd169500d60218035835a00d60dc8035815600d60ac8035827600d61728035806a03ae59a80eb966e03ae0c180ea8157287c055c0f3015703c4055c2a7015702ac0cfc2f5033f2cdc0cfc111033f0ad40cfc19f15b106e602181b9858206e638e8b348087010c0dcc71d1669010e0e98043835a010e0dc8043859a010e59b80438306010e0db804381d6010e0218272837303cc0dcc0f103730a9c0dccb370373083c0dcc273005906de0c181d6835b204c0d6cb39035b2ccc0d6c1d3035b06b40dbc1b703732cdc0dcc1e3037305640dcc1b903930b040e4cb3503930b940e4c14503930b6c5a541b982b206e61738b4a836f0b4c0dbc2b900a506b640981ad967206b20dac057036b083415141ad858a06b60b281ad966606b601a81ad966e072a0d0ca5304a9067e3f48b348117022c0cfc11101d50666409819985720666107819980f606660fe819982b2066600d817082ff2cd40bfc537006105be6bf826a82a7361c0a9cd8902a735fc0a9c19f0535010e40980439672010e160804381e2010e0798043841e010e59b8043854e010e0ac804384fa2d2a00acb37002b0b4c00acb4b002b066400ac585002b010c00ac01503b504a60be812982b20c2a075cb4301d704a4075ca1f01d705dc075c15901d706dc075c0bb01d72ce4075c0eb02a7054c0b7cb3702df0b4c0b7c2b50615054e50f815383a6054e168815394a6054e3f381539696054e129815385ba054e0b38153827603a2075c20f01d72cdc0e54035808200d60758034828f204c18640499672012615c8048809b01340a3c01115b104a60e9817c820f0d040f040eb828a03ae3d5821e805f00bc054c0a9050901fe1b8807f875e01fe03f8ec881ab0b7402940d39672034e0b282da81732ccc04ec04d013b2cd4407404d95ae0036069800d801a013611c804d96820136026809d820202761c5809d871202765a1809d967e02764a7809d87aa02761de8124809b034c026c813009b0034026c04d013b2d0c04ec165013b0ef4184404d801a0136115804d942a0136069804d9026013640b804d820e0136402804d8a56013673f804d856a0136722804d9c3e0136407804d9c0e01366d8804d966e0136077804d804a013670b804d86ce01361bb804d82ba0136505804d94360136120804d999e013606c804d83aa0136175804d9b4a0136181804d9c2601361ae804d83ce01360ad804d80de0136010804d86d60136005804d9d9601361b8804d800201366b8804d85120136060804d853601366c4804d819201360af804d9d8e0136143804d97be013611c804d9e0a01365a0804da03e013604e804d877a01365a5804da0120136184804d824a013627e804d89fe0136082804d829e01360b2804d82c20136059804d9f16013605c804d810a01360e6804d965e0136007804d83ba01360de804d838e01360a8804d814a0136086804d805601367bc804d9ef6013613c804d857e013606a804d809a03ae164810281732d2c05cc21501730ef405cc2df0173046c05cc0b901d72a7c075c3fb01d7086c075c0eb025307dc094c147057d046e122811b857a046e0d6811b83422cba083c2150039034e4098b38819b02ec066c0bd014f048c0bf407b967201ee15a82928037051400dc27301d10036006801b942a2b5a006c817001b2014006c2cf001b01ec006c215001b204c006c01d001b0bfc006cccf001b2b74006cf8b001b36c4006c311001b35fc006cad7001b286c006ca0b001b0904006c16f001b096c006c2b7001b0804006c207001b39fc006c239001b3c14006cb41001b407c006ce1f001b0364006c1c9001b049c006cd71001b361c006cda7001b0c0c006ce19001b0d9c006c1eb001b002c006c0a7001b) (q (ReplayFast.packedGroup 6 0xd400dc2130037084400dcb4b0037006c019c555006706a4146401b895e006e253801b826a006e5a5801b8aaa006e16e828e802b003400acb35002b14dc00ac813002b2ce400ac2c1002b2ccc00ac17f002b010400ac255002b2cbc00ac159002b02ec00ac1cd02e1003659a800d9026003659c800d966600360068015966e005615a8015841e0056169801596960056019801582b20056186801580a600562c28015809e0056157801582ce00560c28015808600562a08015802a006e02c801b80a6006e006801b966a006e409801b9672006e59b801b856a006e169801b809e006e5a5801b8b0a006e119801b9666006e019801b82b2006e107801b855e006e0c2801b8086006e2a0801b803601761ff805d94a601764fb805d8432017610d805d80222a7a021cb3500870ad4021c04304a9014e59a80539026014e59c8053801a014e59b80539666014e019805382b2014e029805d8022017605c805d94a601d2029cb3500a7204c029cb3900a70034029cb3700a70ad4029c2d300a70c34029c14500a7083c029c12d00a70ed4029c05d1685013e59a804f9026013e59c804f801a013e59b804f85a6013e15a804f841e013e5a5804f8b0a013e157804f830a013e019804f82b2013e05f804f8176079200dcb3f0037006c027cb35009f2ccc027c813009f2ce4027c00d009f2cdc027c033009f0564027c2d3009f0ad4027c053009f2d0c027c075009f294c027c20f009f2c7c027c0b9009f16c4027c5af009f013c045c08501170734045c229165d01d659a8075856a01d6059825480bb2cd402ec81300bb2ce402ec00d00bb2cdc02ec2b500bb03545a540599026016619f8b38809f03c4027c0f3009f168c027c129009f0aec157400d801a2d2a024c32b00931d84024c05905dd00d659a803583f200d612b8035817600d65b180358246075a006cb35001b204c006cb39001b003401ac033006b059401a4039902600e659c8039966600e60e58039802202e201acb35006b2ccc01ac813006b003401ac033006b056401acb39006b0ad401ac0f1006b03cc01ac29d006b02ec01ac255006b294c01ac03500732aac0264035966a00d64098035801a00d659c8035806600d60ac8035968600d6079803581e200d614e8035817600d615a8035841e00d60c18035847a00d6597803584aa00d60d58035813600d60658035849e00d62a18035963e00d60ac8035902600d659c803585ba00d60028035807200d6159803587fe00d659f8035902e00d61e0803480732d0c01cc0f1007303dc0274033967200ce15a8040801b2cd4006c813001b2ce4006c2dd001b2ccc006c183001b006c006cb41001b0014006c033001b1da4006c771001b00e4006c1cb001b0044006c00d0093286c024c78d00931e2c024c7870093075c024ca530093078c024c225009302ec024c15900930644024c3090093080c024c04900bb030c02ec38b00bb2a3c02ec76100bb03b402ec19500bb033c02ec27100bb017403ac41300eb09ec03ac3db00eb26a409c40499026012673f80499c0e01266d880499666012601980498ee2012601c80498396012650d80498482012659c8049830601263c6804983ae01260f1804983220126667804985ba012650a804982b201261848049840601266bf8049a03e0126804804981ee0126078804980c201267c58049900a01260e2810480732cd401ccb33007300cc01cc81300732ce401cc2dd0073006c01ccb41007303c401cc0f300730b0401cc27d0073056401cc04900732cbc01ccaab0073078c01cc28b00731e3401cc0bb0073022c01ccb4300732c7c01ccae30073294c01cca4d0073063c01cc25f0073042c01cc22d0073084c01cc18b0073053401cc135007300e403ac58100eb016c03a408b966a022e409808b9672022e160808b9026022e06a8b38809f061c1fd4049830608f2021c0bb00872d8c053403580ae040a019caab0067060c019cb3500672ccc019c45f00671024019c81300672ce4019c2dd0067006c019c0f1006703cc019c03500670b04019c27d0067051c019c03300870a2c021c23d008705f4021c0bb008709cc021cb2f00870214021c1ab0087063c021c1f900870cfc021c34b00870604021c5a3008716c4021c01100870264021c22900872cfc021c3ff00871204021c21b03fd00d659a8035902600d673f80359c0e00d66d88035966600d60778035804a00d670b8035804200d6722803586f200d60058035830600d618d80359c3e00d61b3803586ee00d60ae803580fe00d6205803588be00d659c803585ba00d68048035803600d67828035968200d60478035877200d60938035a03e00d60268035839600d65298035949a00d650a8035941600d6120803585d600d66b880359b4a00d618180359c2600d61ae803583ce00d60ad803580de00d601a804382ce010e5ef8043902e010e667804381b2010e060804382a6010e14d80438192010e0af8043850e010e021804982b20126184804984de012609d804984060126103804987da01266bf8049839a01261998049965e01260de8049831601260c08049838e0126051804982a20126052802a8087204c021ce7f0087387c021ce07008736c4021cb33008703bc021c08f00870ee4021c12700872934021c1cb0087282c021c24100870bac021cda50087) (ReplayFast.packedGroup 6 0x39401ecb2f007b04dc01ec0bd007b020c01ec1ed007b015401ec253007b062401ec03d011301cc044cb410113012c044c90101130674044c7530111020e5a180839696020e070808381d6020e7228083901e020e7038083825a020e59f8083828e020e01680839666020e07780839b62020e01280839c2e020e14480838136020e52680838482020e17580839b4a020e18180839c26020e1b480838132020e6678083942a020e06c80838182020e6b88083855a020e047808380de020e76880838f5e020e0728083826e020e03880839d8a020e76f80839dfa020e01080838016020e1d680838536020e13180839f1a020e80f80839afe020e0b780838666020e1ba8083837a020e08880839d82020e04180af9db602be77c80af83e602be40280af9c3e02be0e380af81ee02be16c80af815e054e07e81d0828f03840a3caa9028f2ccc0a3ca0b03e104be18b82d6825b2d0c096cb4b025b02fc096c08d025b2cbc096c3e1025b2ccc096c0bb025b01a4096c13b025b0ce40dd40e1901e03865a580e1966e0386070812d825a2d0a075c12d1695038659b80e19666030e58f80c38172030e52980c39696030e07580c3818603860708254823f031408fcd7f028d0436599810d839a043608f824281d32ccc074c08501d3068c074ca1b025d038605980e182b2043203bc22b00ef01dc074407d844201f60708416803b01f400e4151839a0a520a7cb33029f074c0a7c26502ed04ae128812b8256073a0a3c39b008d05063d782428253139c094cb41025302ac599411b838e03da021c11b0085035606a804281a7204c069405d902604a2018c81300610136026804280930124021401b9026006a015c05d005504e60218139902609ba028c813061900260048042808f011c028413184da010a096c8130625049e023815682470174178410580ba0412088c04702bd0046008804281cf204c073410d90260c2a00ec8130039018e023806281fb01741cc40f7808e0542079c81305b503c611d804281db0b8402140eb85aa010a071c2070085037e100804281b7058402140d7829e010a065c2ff0085030e15a8042817f059402140bb85ba010a05ac813061102b610180428157010c055c80f01572cd4055c1d30157287c0cc401380262a7a019c033061d02a610b8b34814f0014126407b811601ea051c4e502d5016620f8058812b073404a409f812e027a032c35b00cb0174032400b808e002e1bc800a813b011c04ec36b0015026e1dc81268133011c133408f808e0702045c2c1008501f61658ada802f2cbc00bc0ad002d01ee0c581d880eb03f403aca4700eb068c01a406b949e0a2a02ed009002501662a181de80a700fc597404f827e054a023c8131cfd010e4098b38804f2c7c013c027017100fe0c98298801b10340064013802600fe01f80439026010e59c80438582010e4078b34806b2d0401ac283006b103411b40139666004e0098035901e2cd2009ca990027203c009c03500270564009c0b3002700fc009c81300272ce4009c53700272d2c009c0350027092c009c17b00272a4c009c805002703ec009c01300870be4021c1af00871554021cb2f0087062c021cae300870b2c10c403f807e010e5a18043963e010e54980b880832ccc020c1d30083287c020c2f50083037c020c82d15b500d65998035808200d64098035967200d60218035858200d2021c813008711f45a54041901e2cd201fcb33007f2d2c01fc035007f203c01fcb35007f204c01fcb39007f0b0406a4035953200d6549809c80670ae4019c813167100be0e682748037050400aca53002b14dc54f400d9682003622e800d807e003617b800d80fa091a002c80f000b2cd4002cb33000b204c002cb39000b0034002c015000b006c002c005005f084c017c035005f2cdc017c2b5005f0b4c017c031005f294c017c53b005f00bc019c2cb009900be5a5802f8aaa00be59b802f856200be01780b480632ce4018c0310067048c0194035966a00d64098035967200d65998035802a00d65558035809a00d60068a9280372cd400dcb330037204c00dcb390037003400dc015003714f400dc01b006b2cbc01ac1cd006b00cc01acb37006b2aac01ac04d152500ce59c8033966a00ce15a803380f600ce12a803382b200ce05d81708037003400dcb35003714f400dc81300372ce400dc03100372cdc00dcaab00372cd400dc81300372ce400dcb330037005400dc04d00372a4c00640059026001659c8005800a006e098801b8066006e597801b803600d616e8b4a80672cd4019cb330067204c019cb3900670054019c1cd006700cc01acb37006b0ad401ac041006b056401ac23d006b05c401ac111006b02ec01ac1a10099006e006801b8ab2006e00a801b966a006e409801b9672006e599801b803600d659b8035856a00d61078035806200d652980358a7600d60268035859600d61588035855e00d61558035816a00d602380a88037003400dc01500372cd400dc81300372ce400dcb330037060c00dcaab0037013400dca53003700c400dc01b006b00cc01ac78d006b0c6c01ac45f01ad00ce0c18033801a00ce0db803382fa00ce05d803382b200ce0c8806a8037072c00acb35002b2ccc00ac01500372cdc00dc1830037003400dc5370037204c00dcb3900370b0400dc0050037)))) (q (q (ReplayFast.packedGroup 6 0x5e40b8017811a005e597801782a2005e176801782920092005c8050017387c005c80f0017381c005c0e100170a24005c09b0017205c005cccf00170364005c0c10017013c005c13f001704ac005cda70017070c005ce1300170d74005c00700172c7c005c0b90017293c005cb4b001702ec005cb330017030c005ce450017023c005cdb100170324005c11100170a1c005c25b0017385c005c36700170264005c06f00173bf4005c02100170274005c07f00172934005c0c700170904005c29b00173b1c005c0ef0017407c005cb3f00173b4c005c00b002f056400bc125002f04ec00bc0ad002f35fc00bc333002f06f400bc1c7002f03dc00bc0a5002f3be400bc1f3002f005c00ccf7b003300640824025902e00965a5802587c20096161802580d200961178025810e00961e583da8033029400cc00100332ccc00cc0050033205c00ccb4b0033041c00cc27f00330b6400ccf8b0033023400ccb2f0033054400cc1150219005e70f80178512005e04d8017999e005e06c80178182005e0278017827e005e09580179b4e005e0e180179c26005e1ae80179c8a005e04780178192005e0888017850e005e12d80179c2e005e1b380178132005e03780179dfa005e07780178536005e05d8017824a005e05680179afe005e1998017837a005e0e3801781ee005e05280179df2005e0f9801782b2005e0108017813a005e03f80178002005e80f8017933a005e7c58017820a005e0938017820e005e111801780c2005e0318017836a0202005ced300172cfc005c8050017387c005c80f0017381c005c0e100170a24005c09b0017205c005cccf00170364005c0c10017013c005c13f001704ac005cda70017070c005ce1300170d74005c00700172c7c005c0b90017293c005cb4b001702ec005cb330017030c005ce450017023c005cdb100170324005c11100170a1c005c25b0017385c005c36700170264005c06f00173bf4005c02100170274005c07f00170004005ca4d0017031c005c24100170a6c005cec7001703bc005ca530017407c005c29f0017009c005c041001702cc005cd7f00172d04005cf0500170ccc005c19b001706f4005c1c7001703dc005c0a500173be4005c105001700ac005c00b002f041c00bceed002f3bac00bc0d3002f02d400bc2d9002f0d4c00bcf8b002f035c00bc0db002f048c00bc301002f0f6c00bc4ff002f0d84295400b81c6002e06f800b9df2002e77e800b8336002e769800b967e002e000800b820a002e015800b820e002e776800b9dd6002e16c800b868e002e1a9800b8652002e180800b81ae116a003c817000f2d0c003cb4b000f0384003c0eb000f3914003c263000f3e34003c289000f026c003c80f000f381c003c021000f407c003cccf000f04b4003cb3f000f3b44003c147000f00b4003cb33000f36c4003c0ef000f0094003ce17000f002c003c03d000f0044003c1d1000f0414003c0fd000f0364003c0c1000f04fc003c049000f001c00bc113002f01c400bc2eb002f0eb400bcda5002f0c0c00bce13002f0da400bc2ad002f026400bc08f002f01bc00bc001002f024c00bc111002f0dd400bc16f002f02b406940079686001e05f80079696001e0dd80079666001e07780079b62001e13180079f1a001e1448007901e001e7038007840a001e08b8007834e001e5a08007800e005e03980178716005e00c8017808e005e6bf8017815a005e0f68017843a005e00b832e80932d0c024c0bf00932d2c024c14501e500f65a1803d817e00f65a5803d807a01260a280f2807b2d0c01ecb4b007b038401ec0eb007b391401ec80f007b381c01ec021007b00b401ecb33007b03bc01ecdb1007b009401ece17007b002c01ec289007b026c01ec147007b02e401eca4d007b090401ec2eb007b369401ec303007b384c01ec369007b026401ec07f007b098401ecfe1007b04b401ecb3f007b3b4401ecccf007b098c01ecf8d007b407c01ec03d009335fc024c1b10093023c024c06f00930004024c04900ab039402ac0d900ab04dc02ac0c100ab01c402ac29b00ab05bc02acec500ab0ccc02ac37500ab3b7c02ac1bd00ab044402acefd00ab024c02acec100ab019402acedb00ab058c02acef900ab201402ac1f300a901265a1804996960126070804981d601267228049901e012670380498042012605f8049805a0126599804981de01266d88049804a012670b8049801601261448049813601260a380498172012652680498482012617580499b4a012618180499c2601261b480498132012603f8049999e01260968049967e01264fb8049807a01266bf804983620126047804980de0126000804984c201267f080499da2012613180499f1a012680f8049943e012619c80499e0a012606880498182012614d804982de0126199804986ea01260de80498222012614380499dfa01260cd80498092019e03880678126019e760806780ca019e76d806782c6019e77c8067900a015603380559c3e015608d82d8809301b4024cb3300932d2c024c20500930434024c80500932cbc024c0cf00930654024403d817e00f65a5803d815a03ca016c147005b04b4016cb3f005b27dc016cb43005b02fc016cb4b005b0384016c80f005b2c74016c02d007b294c01eca4d007b2ccc01ec7af007b285401ec1bb007b) (q (ReplayFast.packedGroup 6 0x12c00bc903002f059c00bc74f002f292c00bc323002f047400bc269002f116c050400f9666003e003800f963e003e004800f8002003e5ef800f901e003e070800f902e003e5a5800f8176003e002800f8172003e527800f949a003e529800f8f5e003e0b4800f942a003e059800f85ae003e020800f8596003e072800f803a003e0c6800f965e003e5a0800f829a003e085800f8016003e007801781f2005e0998017810a005e0018017832e005e0ff8017887a005e1548017888e005e2248017888a005e17d801787aa005e19080178232005e59f801781fe005e01f801780ae005e04a801781b6005e0658017812e005e0818017806e005e06e8017826a005e13b80178ee6005e26f80178842005e0a1801780520ca2007c97707e5002e5a5800b8522002e1e3800b8a26002e286800b849e002e12c8b3e80032014000ce1f0003203c000ce0700030384000c2890003026c000c8170003333c000c0d900030304000c04f000304fc000c12b0003369c000c1c30003384c000c35d00032d2c000c00700032c7c000c0b90003293c000ca4d0003294c000c0210003407c000cb33000336c4000c0c3000303bc000c0c90003031c000c25b00033914000c11100030904000ce1700030274000c08f00030a1c000c29b00030d9c000c099000301fc000c06f00030004005cefd0017002c007c00f002f009c00bc041002f35fc00bcf05002f041400bc333002f066c00bc1bd002f071c00bc0f7002f029400bcef9002f006400bc0f5002f0c1400bc061002f0b6400bc127002f041c00bcf8b002f3b4400bc0bf002f0e4c00b4019800e00660708019969600664028019963e006602080199682006670f8019901e006670380198512006604d8019902e0066667801981b200660608019809e006609f8019825600666d3801983860066709801986ba006605c8019949e00665998019818600667228019811e00666d8801984b6006670b801986ce006604c801980de00667828019819200660888019850e006680f80198042006604e801980fe00660778019949a006606380198482006614d8019804e00666bf8019866600660de8019838e006607b8019814a006601580199dd60066776801986a600661a38019803e00661a680199df2006677e8019833600660828019816600660008019800a0066529801980d600660998019805e0066062801980060066597801987360066085801980c6006608380199da200660da8019827a006602b8019853e0066051801981b6006608180198542006606f8328801f2014007ce1f001f203c007ce07001f0384007c289001f026c007c817001f333c007c0d9001f0304007c04f001f04fc007c12b001f369c007c1c3001f384c007c35d001f001c007cb1f001f02e4007ca4f001f2d2c007c0bb001f2ccc007c0c3001f3914007c08f001f36c4007c0c9001f0444007c287001f096c007ce17001f0d9c007c099001f01bc007cefd001f0084007c09d001f01fc007c001001f2934007c0c7001f0904007c29b001f3b1c007c0ef001f0014007d01f001f0564007c125001f04e4007c0ad001f038c007cd7f001f0ccc007c1bd001f071c007c0f7001f0294007cef9001f07cc007c019001f2674007cf8b001f0414007c123001f09fc007c05f001f3de4007c44b001f25dc007c449001f0544007cb2f001f003c012c1b5004b018c012ced1020d00665a5801981760066599801982b2006609d801981c200660038019963e00660638019817200665278019901e00660618019800a00665268019804a00660bc80198266006600c802d845a00b609b802d81ca00b63e382e88033038400cc00700332c7c00cc0b90033201400ccb4b003302ec00cc00b00332ccc00cc019005b3b44016ce1f005b203c016ce07005b0a24016c09b005b205c016cccf005b0364016c0c1005b013c016c13f005b04ac016cda7005b070c016ce13005b0d74016c0c3005b3914016c08f005b36c4016c0c9005b0444016c287005b096c016ce17005b0d9c016c099005b01bc016cefd005b03bc016ca4d005b031c016c241005b0a6c016c125005b02b4016cd7f005b0ccc016c1bd005b071c016c0f7005b0294016cef9005b07cc016c021005b0274016c07f005b0004016d01f005b01c4016c2d9005b041c082402581c200960038025963e009605c8025900a00965a580258176009600580259666009600c80259da2009670f8025901e009670380258512009604d8025902e0096667802581b200960608025809e009609f8025825600966d3802583860096709802586ba009606180259c8a009604780259b620096064802582220096143802584b6009670b802586ce009604c802580de009677e802581de00965268025818e00961208025853600960928025815a00966bf8025866600960de8025838e009607b8025814a009677c802583e600960108025813a009603f80258002009680f8025860a009616c8025820e041200ccf7b0033001c00ccb1f003302e400cca4f0033203c00ccb4b0033201400cc0bb00332ccc00cc0c30033381c00ccdb10033038400cc2890033205c00ccccf003303bc00cca4d0033031c00cc2410033049400cc0ad003335fc00cc1590033002c00cca530033407c00cc1210033005c00ccf8b0033049c0824017800a) (ReplayFast.packedGroup 5 0x4627180118252004610480119682004659b8011842200460fd814a80132d2c004c0010013022c004c00700132d0c004c0bb001303c4004c0fb00132ccc004c145001302cc004c00900230044009c077002716bc0b940099696002600080098116002600380099686002605d800981e2002607d8009966600260598009963e00260048013828a004e407801397be004e00b80138032004e12e801383f2004e0228013849e004e03d8013965e004e01780138486004e084801395aa004a00cc00700332d0c00ccb1f00332d2c00cc0010033022c00cc8170033201400cc0bb003303c400cc00900332f7c00cc5430033006c00cc5a300330afc00cc21b03ed005e5a580178002005e0458017800e005e5a180178176005e07880179666005e0598017901e005e59b80178062005e05480178a8200ca008cb4b00230004008c52f0023005c008c5850023004459b4017800e005e5a18017963e005e5a580178002005e04580178176005e07d80179666005e0a28017901e005e5ef801783fe005e10d80178abe005e00a801782e6005e0d2801783ea005e02d8b4080232d2c008c0010023022c008c0fb00232ccc008c14500232014008c80f00231604008c5830023168c008c5a7002305cc008c25d002307e4008c1f50023025c008c09f00230114008c13500230534008c55d00230434008c0e9002305d4098400f965e003e5a0800f800e003e5a1800f8002003e40b800f8116003e159800f929e003e081800f80b2003e59f800f8712003e18a800f806a003e01d824880170004005cb4b0017022c005c0df001703b402840078002001e5a5800781160352000c00700032d0c000c817000302fc000cccf00032d2c000c00700032d0c000c0e700032cdc000c28900033914000c26300033e34000c00100170acc005c80f0017381c005d01f00172ccc005cdb1001703bc005c00b001f2fd4007cb1d001f0044007c105001f00e4007c04d001f04b4007cb3f001f2504007c0b7001f08c4007c0d9001f000c007c073001f2d04007c0b1001f01e4007c14f001f082c08f400b8172002e5478000800f0004003cb1f000f2a3c05c400197be00060038001963e000605c8001949a0006529800181c2000640780019696000640b800181760006000800b801e002e0ac800b837e002e18b800b825e002e092800b9666002e597800b82d2002e50a800b817a002e085800b8596002e072800b831a002e005801787e6005e0ff8017802e006628f80198a4a00661dd8019836a006659f8019920e00661e38019945a006608e801987a200663a780198c1e006603e8022802f2ccc00bca15002f))) (q (ReplayFast.packedGroup 4 0x43c02e400b8002002e007800b8a86002e003800b9686002e004800b929e002e59f800b928e002e49e800b8566002e008800b9696002e045800b902e002e05d800b81e2002e07d800b9666002e002800b81c6002e005800d848a00360a8800d85ea0036066800d965e00365a0800d80ae0036081800d801a0f02007c007001f2d0c007c009001f253c007cb3f001f251c007c93d001f0044007cb4b001f0004007c08b001f02ec007c0f1001f2ccc007c005001f004c007c245001f0544007c0b3001f010c007c2f5001f2cbc007c085001f015c00740139666004e407801380622cda004cb4b00130004004c08b0013001c004cb43001302ec004c0f100130024009cb1f07a900260808009802200265a58009800200260458009800e00265a1800981760026078800981f600265998009828a002640780098012004e29180138a2e004e594801385f6004e5238013967e004e009801582e600560d2801580ea00560a08015827a014a009cb4b00272014009c0bb00272f7c009c0010027004c00ac33700290026080800880270004009c54300272d2c009c08b0027001c009cb43002702ec009c0f100272f7c009c3fb00270054009c3510027086c20e40119696004600080118116004607d8011966600460a2801180ee0046273801189ba) (q (ReplayFast.packedGroup 2 0x2cd4000c00700032d0c000c00100072d2c001c08b00072014001c005000702ec001cb3300070044001c009000724f4001c94f0007251c001c40300072cfc001c0030017003c005c5430017002c006cb37001b1614006c0ab001b083c006c331001b029c006cb41001b0abc006c40d001b0e24006c091001b) (ReplayFast.packedGroup 0 0x80f0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6200000010000000120002000000000100020000000000000180100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6200000010000000120002000000000100020000000000000180100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x6200000010000000120002000000000100020000000000000180100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 55, 56, 113, 128, 169, 185, 188, 220, 249, 253, 254] 0x6200000010000000120002000000000100020000000000000180100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
