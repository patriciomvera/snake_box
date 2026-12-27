import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735787) (lf 155653) (lf 155653)) (node (lf 10699552938607316860963) (lf 3457381) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 1135012671898615964) (lf 122060287959190)) (node (node (lf 1679517) (lf 2089087) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 14362001413) (lf 128104984289417) (lf 128104984289417)) (lf 106115557105825) (lf 123709890977949)) (node (node (lf 100615985504407) (lf 3260685) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 14362001425) (lf 16040452263) (lf 16040452263)) (lf 57729259987013) (lf 123710025179345)) (node (node (lf 6241361941) (lf 3391803) (lf 6241361941) (lf 6241361941)) (node (lf 3825541145) (lf 131953878499386) (lf 3825541145) (lf 3825541145)) (lf 7449747535) (lf 7047028777))) (node (node (node (lf 1335443) (lf 9372026984762366017710) (lf 1335443) (lf 1335443)) (node (lf 94569275629700) (lf 3408241) (lf 94569275629700) (lf 94569275629700)) (lf 69823216672815) (lf 136904298930391)) (node (node (lf 1433735) (lf 140203706269886) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 17046683653) (lf 102816082665643) (lf 102816082665643)) (lf 11880144576919061954627) (lf 69825498701911)) (node (node (lf 84626873552489231146975240) (lf 3473689) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783085) (lf 17046683665) (lf 106114751783085) (lf 106114751783085)) (lf 128107668971721) (lf 9445746396616225063072)) (node (node (lf 2214846487) (lf 3391811) (lf 2214846487) (lf 2214846487)) (node (lf 1116994424628641944) (lf 123158724870216) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 8781650092566125297862) (lf 1117024664621220008))) (node (node (node (lf 319495) (lf 141303419363505) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3391869) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 1558297154291458074)) (node (node (lf 1543675923) (lf 141304224555201) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 13422362631) (lf 3288703013) (lf 3288703013)) (lf 112163408068740) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3211559) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 169328817668116) (lf 100066832859176) (lf 169328817668116) (lf 169328817668116)) (lf 129206509478091) (lf 7046996005)) (node (node (lf 12819095703) (lf 3178833) (lf 12819095703) (lf 12819095703)) (node (lf 104466222637210) (lf 126458467762266) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353743) (lf 925803))) (node (node (node (lf 368657) (lf 17249018073) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 139269) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568176) (lf 68725987057755)) (node (node (lf 85772108734596) (lf 3293443) (lf 85772108734596) (lf 85772108734596)) (node (lf 4228259887) (lf 16912449543) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 1843297)) (node (node (lf 102815008776339) (lf 3309873) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (lf 6241787981) (lf 131407143297191)) (node (node (lf 123705863954585) (lf 3391835) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311917) (lf 139653412798566) (lf 68723839311917) (lf 68723839311917)) (lf 1531274456746983444) (lf 62129856929895)))) (node (node (node (node (lf 286727) (lf 132507192058063) (lf 286727) (lf 286727)) (node (lf 93469629776035) (lf 3408231) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244511) (lf 1777753)) (node (node (lf 385041) (lf 210015244501054) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 15033171973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 139103322218653)) (node (node (lf 118208171532435) (lf 3211535) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 15033171985) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527523827993837576) (lf 123709890961617)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719513) (lf 109964048269376) (lf 106115288719513) (lf 106115288719513)) (lf 7449731143) (lf 132506789404841))) (node (node (node (lf 1089541) (lf 9372022478413690945710) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 3506545) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 136903762043033)) (node (node (lf 1695919) (lf 141304359002305) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 1105937) (lf 129205167038635) (lf 129205167038635)) (lf 111063963566275) (lf 52232909938767)) (node (node (lf 84628054252200188107210760) (lf 3195163) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 102264782405656) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 811043)) (node (node (lf 4228112411) (lf 3227975) (lf 4228112411) (lf 4228112411)) (node (lf 34638710399003) (lf 16644636744) (lf 34638710399003) (lf 34638710399003)) (lf 53331750395977) (lf 7181459531))) (node (node (node (lf 1368199) (lf 132506789224625) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3539325) (lf 127005338427555) (lf 127005338427555)) (lf 7084410014100092207262) (lf 122610379350171)) (node (node (lf 10403094675) (lf 141303419248833) (lf 10403094675) (lf 10403094675)) (node (lf 368677) (lf 14630469639) (lf 368677) (lf 368677)) (lf 56629748359235) (lf 140202833862815)) (node (node (lf 1269787) (lf 3408169) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 117659019165736) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 61029942616135)) (node (node (lf 1318945) (lf 3391829) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (lf 132506252353737) (lf 876589))) (node (node (node (lf 630789) (lf 16711884985) (lf 630789) (lf 630789)) (node (lf 89464347826477860678582280) (lf 10200743941) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208974138999439392) (lf 6241869853)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 10200743953) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 53332690018337)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101167352037526) (lf 128655075131446) (lf 101167352037526) (lf 101167352037526)) (lf 761933) (lf 127558852591782)) (node (node (lf 123708011454617) (lf 3342685) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714830349899919622172) (lf 139653681234026) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 52232641372183) (lf 62129856897071)))) (node (node (node (node (lf 548899) (lf 140203773485287) (lf 548899) (lf 548899)) (node (lf 3020234789) (lf 3539303) (lf 3020234789) (lf 3020234789)) (lf 69823350956087) (lf 53332287348809)) (node (node (lf 385055) (lf 141304358887615) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 15704342533) (lf 32438747504683) (lf 32438747504683)) (lf 9445602264933327044768) (lf 1135028616763637916)) (node (node (lf 7895918115861830975622) (lf 3326223) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 15704342545) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013063) (lf 141302345474209)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297241) (lf 126456722931776) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 136905372803273))) (node (node (node (lf 565253) (lf 7584210993) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 3473779) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 136903761928345)) (node (node (lf 270353) (lf 141304358904033) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 11274616839) (lf 129205167022243) (lf 129205167022243)) (lf 5167947843) (lf 69825364451359)) (node (node (lf 101715094462601) (lf 3178785) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607913) (lf 119856968712216) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 7181459523)) (node (node (lf 6375858207) (lf 3424585) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371881811994) (lf 123159664394326) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553310987325458780586000) (lf 61030076801067))) (node (node (node (lf 79790579942186610048679940) (lf 1085498367650955440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 3441023) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588483047582) (lf 999920078253801626)) (node (node (lf 1677893651) (lf 9482761497348356702400) (lf 1677893651) (lf 1677893651)) (node (lf 12684992683) (lf 15435874311) (lf 12684992683) (lf 12684992683)) (lf 47834057990211) (lf 140202699612367)) (node (node (lf 50031738707987) (lf 3522857) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 128654135607336) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 35736342732825) (lf 3539285) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 131956428636256) (lf 68723839311931) (lf 68723839311931)) (lf 8855446076609906933904) (lf 925773))) (node (node (node (lf 9887797121271134814212) (lf 136904835801273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 12214255621) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 6510321693)) (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 12214255633) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 12986944728738600517664)) (node (node (lf 2214830107) (lf 3408183) (lf 2214830107) (lf 2214830107)) (node (lf 4362543159) (lf 139650191573046) (lf 4362543159) (lf 4362543159)) (lf 14027432133) (lf 7584161895)) (node (node (lf 8265006124671624741008) (lf 3408225) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100906021037) (lf 16913465468) (lf 139100906021037) (lf 139100906021037)) (lf 1540279456911376406) (lf 61030076833839)))) (node (node (node (node (lf 1597573) (lf 140203773485231) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 3285391) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148511) (lf 6510288921)) (node (node (lf 1302673) (lf 140754603065534) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 2031621) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 53332690034767)) (node (node (lf 18143619768341) (lf 3277079) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 2031633) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119310502125705) (lf 8302034753247350751392)) (node (node (lf 14832607389) (lf 3473729) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 138551351017536) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443) (lf 1117024664621465800))) (node (node (node (lf 1613957) (lf 141303419363561) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3449251) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117023) (lf 1117015867454455960)) (node (node (lf 1319057) (lf 141304224751841) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 12482723847) (lf 1417261) (lf 1417261)) (lf 630853) (lf 123710025195735)) (node (node (lf 101715631349897) (lf 3293473) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094107685) (lf 131951596797976) (lf 4094107685) (lf 4094107685)) (lf 12175256455500821782594) (lf 811077)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559963) (lf 16644751446) (lf 105016045559963) (lf 105016045559963)) (lf 123709085573325) (lf 15973834922))) (node (node (node (lf 6198790635083801870468) (lf 3031138) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 57349) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 122060489179290)) (node (node (lf 204821) (lf 3219847) (lf 204821) (lf 204821)) (node (lf 846773498580123812) (lf 16107044871) (lf 846773498580123812) (lf 846773498580123812)) (lf 98530627489893313900199942) (lf 8265145767599913156766)) (node (node (lf 120407194837147) (lf 3260715) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 139649252048936) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 87045020344130017658339344) (lf 3473751) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723570860077) (lf 128658296356966) (lf 68723570860077) (lf 68723570860077)) (lf 186923151458372) (lf 1024077))) (node (node (node (lf 1286277) (lf 17249050845) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 12885426181) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 8389369885)) (node (node (lf 84023517546408279781031942) (lf 3293449) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 12885426193) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 2214830101) (lf 3522871) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558553) (lf 119859250413626) (lf 35737953558553) (lf 35737953558553)) (lf 1695823) (lf 62129454243881)) (node (node (lf 6644080675) (lf 3514795) (lf 6644080675) (lf 6644080675)) (lf 864795044787617948) (lf 122610110881943) (lf 69826438291503))))) (node (node (node (node (node (lf 286725) (lf 132507192090831) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 3506533) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 118761685827734)) (node (node (lf 1679533) (lf 69826438225983) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 14362386518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 3293453) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 14362484822) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 141302345490641)) (node (node (lf 6241624093) (lf 3440955) (lf 6241624093) (lf 6241624093)) (node (lf 35737953443865) (lf 16644522042) (lf 35737953443865) (lf 35737953443865)) (lf 5302214727) (lf 62129453998121))) (node (node (node (lf 1597587) (lf 8855513644349823500462) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3441009) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 123709622509721)) (node (node (lf 1695879) (lf 141304359002361) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 17046741118) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 84628054144109948558278664) (lf 3490073) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030849709) (lf 17046839422) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035209) (lf 843875)) (node (node (lf 4228128799) (lf 3424579) (lf 4228128799) (lf 4228128799)) (node (lf 1116998273120665752) (lf 126457259802696) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1712209) (lf 1925227))) (node (node (node (lf 581639) (lf 132507191877809) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 3416479) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 1558296054712582170)) (node (node (lf 1812111379) (lf 141303956250849) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 13422878792) (lf 4094042157) (lf 4094042157)) (lf 112163609419908) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 3227943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 169328549068820) (lf 102265856147496) (lf 169328549068820) (lf 169328549068820)) (lf 120410282221763) (lf 565285)) (node (node (lf 14966579351) (lf 3211601) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 128657491050586) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085556937) (lf 8389533803))) (node (node (node (lf 630801) (lf 17249018041) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 1187845) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568160) (lf 53332555816989)) (node (node (lf 1237015) (lf 3326211) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 16912539772) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 53332690051161)) (node (node (lf 120407194820755) (lf 3375413) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (lf 663629) (lf 130857454854342)) (node (node (lf 123708011454623) (lf 3440987) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311901) (lf 131957099724906) (lf 68723839311901) (lf 68723839311901)) (lf 1761367) (lf 69826572574827)))) (node (node (node (node (lf 548871) (lf 132507192058031) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 3424615) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 6510288983)) (node (node (lf 647185) (lf 1720444884026638398) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 15033475168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 1135030266232520908)) (node (node (lf 118209782145171) (lf 3244303) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695688745) (lf 15033573472) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527527676485877768) (lf 123709890961569)) (node (node (lf 12684861595) (lf 3162431) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (lf 7449862223) (lf 136904835915977))) (node (node (node (lf 73733) (lf 1974385) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3359091) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 136904298930377)) (node (node (lf 927837191354318982) (lf 141304358969585) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 1187975) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 69825364451415)) (node (node (lf 84628054252200188107194376) (lf 3244315) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 105563317338136) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 7181492323)) (node (node (lf 6375596059) (lf 3342663) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 138551887888456) (lf 34638576050203) (lf 34638576050203)) (lf 62127843418185) (lf 7181459499))) (node (node (node (lf 1630343) (lf 141303419117745) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 3359103) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751548590) (lf 121510733373595)) (node (node (lf 10403111059) (lf 9482770506747171569856) (lf 10403111059) (lf 10403111059)) (node (lf 499757) (lf 14630838362) (lf 499757) (lf 499757)) (lf 47834058006599) (lf 122610245099727)) (node (node (lf 32437539397651) (lf 3424553) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638441930775) (lf 119858042454056) (lf 34638441930775) (lf 34638441930775)) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 35736342749209) (lf 3424597) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362575931) (lf 139652607492186) (lf 4362575931) (lf 4362575931)) (lf 8265082710607389065360) (lf 8389484621))) (node (node (node (lf 368669) (lf 141303956185305) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 10201636888) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421881) (lf 68725718605853)) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 10201735192) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 53332555735073)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552431766) (lf 131953610063926) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 3318163) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187757) (lf 16644964464) (lf 106115557187757) (lf 106115557187757)) (lf 1540282755513507910) (lf 69826572574799)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411994831) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020234789) (lf 3391851) (lf 3020234789) (lf 3020234789)) (lf 69823350956079) (lf 53332287348761)) (node (node (lf 647199) (lf 141304358756543) (lf 647199) (lf 647199)) (node (lf 32438613270563) (lf 15704563818) (lf 32438613270563) (lf 32438613270563)) (lf 9445602263833815416992) (lf 1135030266232406172)) (node (node (lf 7896026205551489900678) (lf 3162391) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446957) (lf 15704662122) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035271) (lf 123709622460577)) (node (node (lf 14832378013) (lf 3375425) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 128655746220096) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831) (lf 136905372803241))) (node (node (node (lf 1122437) (lf 62129856716849) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 3506547) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 1117015867454570696)) (node (node (lf 401425) (lf 141304358904001) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 11275395112) (lf 837765199746654370) (lf 837765199746654370)) (lf 565315) (lf 69825364418639)) (node (node (lf 119307280507017) (lf 3211553) (lf 119307280507017) (lf 119307280507017)) (node (lf 7084346957107568115856) (lf 123155503644696) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 7181459491)) (node (node (lf 10805829787) (lf 3457353) (lf 10805829787) (lf 10805829787)) (node (lf 1414163272302936090) (lf 126458199326806) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553901283135817486237712) (lf 13355938164155175485482))) (node (node (node (lf 79791760533807327459983364) (lf 1153054011731607728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 3473791) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 122060556427418)) (node (node (lf 1677893651) (lf 3162371) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 15436144742) (lf 11879686309) (lf 11879686309)) (lf 56630151012419) (lf 140202699612319)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973103861798) (lf 131952670539816) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053955576194228418) (lf 108202919607636519910162470)) (node (node (lf 53328528777241) (lf 3359063) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094124077) (lf 16644833376) (lf 4094124077) (lf 4094124077)) (lf 6241853461) (lf 925741))) (node (node (node (lf 1286289) (lf 1153058409375531192) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 12214902838) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389089) (lf 68725987057741)) (node (node (lf 47832447049751) (lf 3178761) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 12215001142) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 1946378261) (lf 3424567) (lf 1946378261) (lf 1946378261)) (node (lf 3825655849) (lf 105565599039546) (lf 3825655849) (lf 3825655849)) (lf 14832771277) (lf 7047274569)) (node (node (lf 1335331) (lf 3440993) (lf 1335331) (lf 1335331)) (node (lf 139100906021021) (lf 17047683198) (lf 139100906021021) (lf 139100906021021)) (lf 12617996333166656798742) (lf 69826438324303)))) (node (node (node (node (lf 1204359) (lf 140203773452495) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 3309935) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705591) (lf 5973286937)) (node (node (lf 1433745) (lf 140754602934462) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 2031749) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 69825498701915)) (node (node (lf 31338296188951) (lf 3375385) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494649641645491191824) (lf 2031761) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035269) (lf 9445746397716005191840)) (node (node (lf 8117414157133615939732) (lf 3522881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864792845495894168) (lf 139650862661696) (lf 864792845495894168) (lf 864792845495894168)) (lf 14966972615) (lf 1117024664621465768))) (node (node (node (lf 1105927) (lf 132507192074449) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 3187075) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 1794139)) (node (node (lf 1450129) (lf 141304224751809) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 12483354682) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 119309428072601) (lf 3391779) (lf 119309428072601) (lf 119309428072601)) (node (lf 4094107669) (lf 16644243480) (lf 4094107669) (lf 4094107669)) (lf 12175328513094859710530) (lf 811045)) (node (node (lf 10671579287) (lf 3195211) (lf 10671579287) (lf 10671579287)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (lf 132505178595533) (lf 130857655943338))) (node (node (node (lf 7379382255801213173892) (lf 2072825) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 1105925) (lf 26940786663461) (lf 26940786663461)) (lf 35738356228129) (lf 1810525)) (node (node (lf 237589) (lf 3227907) (lf 237589) (lf 237589)) (node (lf 1433647) (lf 16107233392) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 9371954918371161129118)) (node (node (lf 102814874558611) (lf 3309867) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973036613654) (lf 102266795671606) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 87046200935750735069642768) (lf 3490135) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362575917) (lf 131956831289446) (lf 4362575917) (lf 4362575917)) (lf 186923151458324) (lf 1024045))) (node (node (node (lf 1417349) (lf 17249050813) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 12885991488) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744801) (lf 105181121531399715726917660)) (node (node (lf 87421443301523) (lf 3178765) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 12886089792) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3178809) (lf 4093911069) (lf 4093911069)) (node (lf 31339772715033) (lf 123157785346106) (lf 31339772715033) (lf 31339772715033)) (lf 5436465227) (lf 57731273269289)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (lf 1135012671898730668) (lf 119311441649815) (lf 110620845065368920025317422))))) (node (node (node (node (node (lf 548869) (lf 132507192090799) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 999917878962077846)) (node (node (lf 918828892453732484) (lf 210015244632158) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 14630469637) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115288670369) (lf 139103053766813)) (node (node (lf 118209782161559) (lf 3326221) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 14630469649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933166964745) (lf 123710025113761)) (node (node (lf 85837127663781805736280084) (lf 3522875) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11511056563710617518104) (lf 138550948364346) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 7449731147) (lf 136905372803303))) (node (node (node (lf 1597603) (lf 9372026984762365821102) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3457393) (lf 30239321546787) (lf 30239321546787)) (lf 96111964126363120197550110) (lf 136903762043081)) (node (node (lf 1433759) (lf 141304359002353) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 139271) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 84628054252200188107210772) (lf 3522841) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 92369177608216) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 876643)) (node (node (lf 6375612447) (lf 3490115) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 128656283091016) (lf 1531963) (lf 1531963)) (lf 53331750412361) (lf 7449960523))) (node (node (node (lf 1122439) (lf 141303419314385) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 3441021) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 1558297154224209946)) (node (node (lf 1812127763) (lf 141303956250817) (lf 1812127763) (lf 1812127763)) (node (lf 401453) (lf 14362001415) (lf 401453) (lf 401453)) (lf 1630279) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3309863) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 169328817504276) (lf 105564391079976) (lf 169328817504276) (lf 169328817504276)) (lf 129206375243971) (lf 1603338648525766692)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (node (lf 103366643761306) (lf 131956025983066) (lf 103366643761306) (lf 103366643761306)) (lf 132505178579145) (lf 1024107))) (node (node (node (lf 237573) (lf 16712016089) (lf 237573) (lf 237573)) (node (lf 89464347790445215167578120) (lf 1089553) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238779502624) (lf 6241869901)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 17046683655) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 53332690051153)) (node (node (lf 120409073901723) (lf 3391797) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954168998) (lf 123157516910646) (lf 104465954168998) (lf 104465954168998)) (lf 6241755205) (lf 130857454854310)) (node (node (lf 106113677893785) (lf 3490139) (lf 106113677893785) (lf 106113677893785)) (node (lf 8389107757) (lf 16644915306) (lf 8389107757) (lf 8389107757)) (lf 52232775720983) (lf 69826572574823)))) (node (node (node (node (lf 286739) (lf 140203907735759) (lf 286739) (lf 286739)) (node (lf 2751766563) (lf 3457383) (lf 2751766563) (lf 2751766563)) (lf 35738356211759) (lf 5973401673)) (node (node (lf 253959) (lf 1720444884026638398) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 15435874309) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 1008927827197264028)) (node (node (lf 118209782210711) (lf 3260687) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446959) (lf 15435874321) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485861384) (lf 141302345474257)) (node (node (lf 14832345243) (lf 3277119) (lf 14832345243) (lf 14832345243)) (node (lf 101717107875993) (lf 119859653066816) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 136904835915945))) (node (node (node (lf 172037) (lf 7584211049) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 3391859) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 123709622395033)) (node (node (lf 1187857) (lf 141304358969569) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 10200743943) (lf 129204361715875) (lf 129204361715875)) (lf 4899512387) (lf 52232909938719)) (node (node (lf 101715631349911) (lf 3277083) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030833321) (lf 109961363914776) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 6913024067)) (node (node (lf 4228112407) (lf 3375433) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455803985946) (lf 139651399532616) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192781) (lf 7181262891))) (node (node (node (lf 1122313) (lf 1153054011731804368) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 3383707) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751548574) (lf 122610245001371)) (node (node (lf 84672462880915) (lf 9482770506746634698944) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 15033171975) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 140202699612375)) (node (node (lf 50031738724379) (lf 3457321) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772698647) (lf 123156577386536) (lf 31339772698647) (lf 31339772698647)) (lf 129207314800843) (lf 61029808365607)) (node (node (lf 53328528793625) (lf 3473749) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 126458870415456) (lf 35738222026797) (lf 35738222026797)) (lf 8855378520966094717072) (lf 8389484589))) (node (node (node (lf 630813) (lf 141303956185273) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 11274616837) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 6510321741)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 11274616849) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 12986944728738600517712)) (node (node (lf 981886983952629915) (lf 3522869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465886920854) (lf 16644489270) (lf 104465886920854) (lf 104465886920854)) (lf 13758980293) (lf 130857387475110)) (node (node (lf 8264866511433774596240) (lf 3342687) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187741) (lf 138554572243056) (lf 106115557187741) (lf 106115557187741)) (lf 12617996333166656798742) (lf 69826572574767)))) (node (node (node (node (lf 1204357) (lf 131407411994799) (lf 1204357) (lf 1204357)) (node (lf 335909) (lf 3441003) (lf 335909) (lf 335909)) (lf 69823350956063) (lf 48934106505241)) (node (node (lf 647215) (lf 140203773386943) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 16107044869) (lf 58827831877675) (lf 58827831877675)) (lf 1597507) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 3211543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446953) (lf 16107044881) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614601) (lf 141302345375905)) (node (node (lf 12684861589) (lf 3408193) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 131954281152576) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 132506789159081))) (node (node (node (lf 1220741) (lf 7583965233) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 3539315) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117047) (lf 1008925627905540248)) (node (node (lf 663569) (lf 141304358772929) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 12214255623) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167980613) (lf 69825364418591)) (node (node (lf 119309428007063) (lf 3244321) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855234388183685070992) (lf 126454038577176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 7047241797)) (node (node (lf 10805829783) (lf 3490121) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814563866) (lf 128657222615126) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 101553901350691461298487312) (lf 131407411765419))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464106941382832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 3506559) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 172051) (lf 3187075) (lf 172051) (lf 172051)) (node (lf 12685025453) (lf 15704342535) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861782) (lf 16644374568) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1053962173398212802) (lf 13208337187768711561254)) (node (node (lf 53330676293661) (lf 3408215) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094124061) (lf 138553498501216) (lf 4094124061) (lf 4094124061)) (lf 5973254165) (lf 8389533773))) (node (node (node (lf 1417361) (lf 2072701) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 12482723845) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744825) (lf 68725987057693)) (node (node (lf 84022336846697872777953286) (lf 3211529) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 12482723857) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 12986944728738332016672)) (node (node (lf 4093878299) (lf 3473719) (lf 4093878299) (lf 4093878299)) (node (lf 3825655833) (lf 109963645616186) (lf 3825655833) (lf 3825655833)) (lf 14832738501) (lf 7047274537)) (node (node (lf 2617548835) (lf 3473761) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472877) (lf 139654889193596) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446259734) (lf 69826438324271)))) (node (node (node (node (lf 1335431) (lf 140203773452463) (lf 1335431) (lf 1335431)) (node (lf 92370051022980) (lf 3342703) (lf 92370051022980) (lf 92370051022980)) (lf 69823216705583) (lf 53332287234073)) (node (node (lf 1695889) (lf 1153061708313116862) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 16912449541) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 53332690034719)) (node (node (lf 48930482233367) (lf 3408153) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494649641645356941328) (lf 16912449553) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128107668906181) (lf 9445746397716005126304)) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780456) (lf 117661166649416) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16040714439) (lf 1080992019110232232))) (node (node (node (lf 73735) (lf 132507192074417) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 3219847) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 52233044189211)) (node (node (lf 1712273) (lf 141304224686305) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 12885426183) (lf 3020251173) (lf 3020251173)) (lf 918844288368394372) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3522851) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825508373) (lf 138548666662936) (lf 3825508373) (lf 3825508373)) (lf 12175328519692063703115) (lf 860229)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 139652339056726) (lf 105015911211163) (lf 105015911211163)) (lf 123709085573321) (lf 15772237994))) (node (node (node (lf 7379454313395251101828) (lf 2064632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 1089543) (lf 31338833158153) (lf 31338833158153)) (lf 35738356162593) (lf 6510321755)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 2031623) (lf 3288719403) (lf 3288719403)) (lf 98531217821735768159698950) (lf 9371954918370892693662)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 105565330604086) (lf 105015777091751) (lf 105015777091751)) (lf 630859) (lf 131407277777063)) (node (node (lf 87046201075363972919820304) (lf 3539287) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362575901) (lf 16644882534) (lf 4362575901) (lf 4362575901)) (lf 186922882859028) (lf 13429788193594112835628))) (node (node (node (lf 1679493) (lf 16980353213) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 13422362629) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171377) (lf 123709890977997)) (node (node (lf 100615582834835) (lf 3195149) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 13422362641) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 141302345490653)) (node (node (lf 6241394717) (lf 3309881) (lf 6241394717) (lf 6241394717)) (node (lf 4362543145) (lf 126456320278586) (lf 4362543145) (lf 4362543145)) (lf 5436465223) (lf 7584161865)) (node (node (lf 6644097059) (lf 3391845) (lf 6644097059) (lf 6644097059)) (lf 1135012671898730652) (lf 122609976533143) (lf 110621361574202983892762670))))) (node (node (node (node (node (lf 155655) (lf 140203907735783) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 122060220711062)) (node (node (lf 253969) (lf 210015244632126) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 14630821978) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197630113) (lf 139103322218701)) (node (node (lf 100615985488019) (lf 3162383) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877828) (lf 141302345490593)) (node (node (lf 10805813403) (lf 3178813) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719529) (lf 139650460008506) (lf 106115288719529) (lf 106115288719529)) (lf 6375989319) (lf 132506789404873))) (node (node (node (lf 873787397950718084) (lf 9372026984762097385646) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 3482023) (lf 56627600613411) (lf 56627600613411)) (lf 96114251527134608588390430) (lf 119311441666201)) (node (node (lf 1695903) (lf 141304359002337) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 1187847) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 84628054252196339615170568) (lf 3162395) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 100065759117336) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 811075)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399019) (lf 131954818023496) (lf 34638710399019) (lf 34638710399019)) (lf 62128917192783) (lf 7449960491))) (node (node (node (lf 1237127) (lf 141303419314353) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 3506557) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 122610379350219)) (node (node (lf 10134659219) (lf 141303956119745) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 14362402902) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 3375401) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674337337364) (lf 109962437656616) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 129207314784459) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3375445) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466155389082) (lf 16644784218) (lf 104466155389082) (lf 104466155389082)) (lf 132506252353741) (lf 876621))) (node (node (node (lf 368645) (lf 16712016057) (lf 368645) (lf 368645)) (node (lf 89464347826474012186542088) (lf 1187973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238511067168) (lf 8389369947)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 17046757502) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 53332690051105)) (node (node (lf 120409073868947) (lf 3424565) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954168982) (lf 126456051843126) (lf 104465954168982) (lf 104465954168982)) (lf 630853) (lf 1071984270166769830)) (node (node (lf 123708011454621) (lf 3195229) (lf 123708011454621) (lf 123708011454621)) (node (lf 8389107741) (lf 138554169589866) (lf 8389107741) (lf 8389107741)) (lf 48934106488855) (lf 62129856897103)))) (node (node (node (node (lf 548883) (lf 140203907735727) (lf 548883) (lf 548883)) (node (lf 303139) (lf 3506535) (lf 303139) (lf 303139)) (lf 35738356211743) (lf 5973401625)) (node (node (lf 647175) (lf 141304358887647) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 15436128358) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 1135030266232520860)) (node (node (lf 6715326495144419672198) (lf 3293455) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416605737) (lf 15436226662) (lf 35737416605737) (lf 35737416605737)) (lf 128106595147973) (lf 123709890896033)) (node (node (lf 10805813397) (lf 3309887) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297257) (lf 123158187999296) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 128108608430249))) (node (node (node (lf 303109) (lf 7584211025) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 3424627) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117051) (lf 136904298930329)) (node (node (lf 139273) (lf 141304358969537) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 10201653272) (lf 129205167055019) (lf 129205167055019)) (lf 4899512387) (lf 69825364451407)) (node (node (lf 119307817394327) (lf 3440925) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607917) (lf 117657945423896) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 6913024035)) (node (node (lf 6375596055) (lf 3408201) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371881812010) (lf 119861129461846) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62128917192777) (lf 61030076801099))) (node (node (node (lf 40134926082057) (lf 1153054011731804336) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 3408255) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751483038) (lf 122060556427466)) (node (node (lf 1220629) (lf 9482770504547611443392) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 15033491552) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 3506473) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 126455112319016) (lf 34638307581975) (lf 34638307581975)) (lf 129207314768067) (lf 13208364209916567371846)) (node (node (lf 53330676293663) (lf 3490133) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 128657893703776) (lf 35738222026781) (lf 35738222026781)) (lf 8855446076609906966672) (lf 1024113))) (node (node (node (lf 630829) (lf 141303956054201) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 11275378728) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421857) (lf 8389402717)) (node (node (lf 47830836371475) (lf 3547567) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 11275477032) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 106389051217826615441096736)) (node (node (lf 1286173) (lf 3359031) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 1908841)) (node (node (lf 8265006124671624773776) (lf 3375457) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472891) (lf 139654083887216) (lf 139101174472891) (lf 139101174472891)) (lf 1540282755513507862) (lf 69826438324327)))) (node (node (node (node (lf 1335429) (lf 140203773485263) (lf 1335429) (lf 1335429)) (node (lf 368677) (lf 3342701) (lf 368677) (lf 368677)) (lf 34638576148527) (lf 6510288969)) (node (node (lf 9961593105864873607174) (lf 140754603065566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 16107217008) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 1253401) (lf 3227927) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 16107315312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668906183) (lf 9445746397716005191888)) (node (node (lf 14832345237) (lf 3440961) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184537) (lf 16644571200) (lf 136902151184537) (lf 136902151184537)) (lf 14966972619) (lf 136904835670185))) (node (node (node (lf 1351813) (lf 13577312605488242360368) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 3252619) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117039) (lf 1117012018962432152)) (node (node (lf 1187977) (lf 141304224751857) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 12214919222) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 598085) (lf 105784551419033653416149022)) (node (node (lf 119309428007061) (lf 3277089) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 128653061865496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 7047241765)) (node (node (lf 12819112095) (lf 3539273) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 131955757547606) (lf 105016045559979) (lf 105016045559979)) (lf 114912858317001) (lf 15973834954))) (node (node (node (lf 110512261243017) (lf 1153054011328954544) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 3539327) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356260913) (lf 120960977551514)) (node (node (lf 1946361877) (lf 3195139) (lf 1946361877) (lf 1946361877)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3244331) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396146674501730326) (lf 138549740404776) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 53330676293657) (lf 3424599) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389107771) (lf 139653010145376) (lf 8389107771) (lf 8389107771)) (lf 6241689621) (lf 8389533741))) (node (node (node (lf 1679505) (lf 208915598639164) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 12483338298) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 8389369933)) (node (node (lf 84023517438318590189256710) (lf 3227913) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 12483436602) (lf 16040468655) (lf 16040468655)) (lf 8486466157489772093574) (lf 12986944727638820388896)) (node (node (lf 6241361947) (lf 3506487) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558569) (lf 117660227125306) (lf 35737953558569) (lf 35737953558569)) (lf 990906280989769924) (lf 62129454243913)) (node (node (lf 2885984291) (lf 3490145) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 122610110881991) (lf 69826438291535)))) (node (node (node (node (lf 1597575) (lf 9372026984762366017742) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 3375473) (lf 94569074278532) (lf 94569074278532)) (lf 69823216705567) (lf 123709622509769)) (node (node (lf 1302663) (lf 1153061708313116862) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 16912523388) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6644392003) (lf 53332690001999)) (node (node (lf 48932092846103) (lf 3424537) (lf 48932092846103) (lf 48932092846103)) (node (lf 97318524526761) (lf 16912621692) (lf 97318524526761) (lf 97318524526761)) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 2214846491) (lf 3359043) (lf 2214846491) (lf 2214846491)) (node (lf 1116998273120780440) (lf 119860189937736) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16040845519) (lf 1117020816129196200))) (node (node (node (lf 188423) (lf 141303419363537) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 3375485) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 1558297154291458122)) (node (node (lf 1204243) (lf 141304224686273) (lf 1204243) (lf 1204243)) (node (lf 368683) (lf 12886007872) (lf 368683) (lf 368683)) (lf 109964384813188) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3162407) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 169328817668132) (lf 139648178307096) (lf 169328817668132) (lf 169328817668132)) (lf 120410416455883) (lf 860197)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (node (lf 104466222637226) (lf 123159932829786) (lf 104466222637226) (lf 104466222637226)) (lf 132505178595529) (lf 130857655943338))) (node (node (node (lf 237585) (lf 17249018089) (lf 237585) (lf 237585)) (node (lf 57728185999397) (lf 1106053) (lf 57728185999397) (lf 57728185999397)) (lf 96716463925156082222497824) (lf 53332555817037)) (node (node (lf 85771907383428) (lf 3260675) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719399) (lf 2031751) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 9371950412022486253726)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 109963377180726) (lf 105015777091735) (lf 105015777091735)) (lf 5436448837) (lf 128108608413863)) (node (node (lf 106113677910169) (lf 3359067) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389140541) (lf 138553901154406) (lf 8389140541) (lf 8389140541)) (lf 186923151294484) (lf 1957999))) (node (node (node (lf 1417373) (lf 140754468700348) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 13422862408) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171361) (lf 139103322218715)) (node (node (lf 118207768879251) (lf 3244301) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 13422960712) (lf 12819226791) (lf 12819226791)) (lf 48933166964805) (lf 123710025212065)) (node (node (lf 4093878293) (lf 3359035) (lf 4093878293) (lf 4093878293)) (node (lf 4362543129) (lf 128655343566906) (lf 4362543129) (lf 4362543129)) (lf 6376005711) (lf 7584161833)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 122060287959238) (lf 132507192090855))))))
set_option maxRecDepth 524288 in
private def p2178986 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xac6858873072a180c53684e904ce1dd45464d0b805e00ac3b787971a1524264848a9899e7290c4b2490980ca2984016802b0002296446388af15122a84210841b02a624a446c8909012e1a946798a4b11e2246c69f812a9a6b046c016802b1a6a352c1a68c85192b04ac64a891c9aa316bc54a4d4d8d721802696cd33154132166428a989a0717243ca8856990b1824111861b14fa34b46428873151a0e546814d418c1235026a5c11b1a9635326a7c9af13fb290c4fe4d4b823e337a6a4cc21128d34d608d81a7005a00ac6a4834d1a7e04ac48d88f1149634d45448d4b00ca29840008a591112221c352869b05da348a6a4c11b1a923532491c9f9124535361ba802d005604ac48d88f112de0d4a6a4c0e3023e35246a5caa1115e2a626a4c6091a9134fe30c8d3e9a93180434a88891a8f2944474897306a534fe5448d35918e2a62634ca711502069c0a48a6314b60194530800114b231a469a8d3f080633c42068405154229d40a9892911b2242404b85791a8e226444d86d701560bf41e34d47953235164568d438c322a2269fcd3f14e1350630c861b151229f43618d3c9a7f0de466f4d3d89d2181269dc3c9078134e63f787589a6f25bc52689929a6b2a04634860914e20de4071834f1532216c54e8d331542180463bc69507be31dc4444d338c12186466a8a889a5b088c6428d2c9a630f7c23149279476249a697c61b14f934b654687971a0708b45364c6994e20de408d802d005604ac48d88f112de340c2018c6906a534960e2845098d3247c4748997123623c452581a71a4a31a454e4d278c421802634c40314c6296c0328a6100022964231846707a20b7c53a81531252236448480970af231a45508d1d9112162c4434d198cb6194a681c91f11d227cc4cb891d11ce259448d88f1149625bc0d38d271a322a740a4802f005a340c1a34d199a3234745508d2b88220d4a68ec14914c6296c017802d1a3a226444d84050dae1b5453a80ab05fa0f0c1e483469a33345c5508411110e119c1718d189a4f0d3c6928d27153934a6361889a9a4f247c47489970292118c681c3c907a2340a692c85b1531348e04b81551212348651e89289a3f1dbc017802b045a09ac54683150f0a2a5268eca6314b6226444d86950d861b5c36a8a890156203c54a8d1b88ce20d437a4d1980ca29840008a591112221c2c580971212236449481550d362a2445c8a989a2f228c54c4d158d422a644448a4b11e2271c67b4d138bd616244424d118fd62212687c3310921343635d854d0ca9342e1338a6c9a1300bc01683df068e258c4b288f111ce292c4ca88871a0f20c42304d058b82214a681c3c114e934061e8887699ff25a4133894d91d6253267ec85912c629345154cfb8d96153432c4cf987de0f0267bc031005a216c54e8cf58cde1782679c8c5110a1fac54a4cf1834e01940008a59081610440a980f9125228f448a4cef8d2a2212676c807113129065218a4099d732ac4b1411b823a046c6734ce9871e3392673c02f005a0d0c4b588ed139e338a672c24506d1338e018802d0bb93386362860099bf00bc016834319bb0d4c66dcc2112c533664738a0899af1a543004cd58d861802669caa1086a0d9a668c6cf0c0d333e1c78368999b153c32c496d91de25b2665c39506620a2a664c807112d331e4b18cc591e2292c4434cc387ea0212649ca431925330647689ce997f177465eca01144e273265dc3431973273c65bc9f912d532d64d78cb394862722658ccab135932be3a28cad98a625a2655ca4d149532a63668606994f198443b4ca5899a1d3a651c7230e8932861a1896b11da273c2ee4943946e250a64fc85b153932564738c94993b0ebc64dc8f112fd32663c388070ed5325e017802d06853256017802d192725941a149b591da26d2648c4d70bd6162c3a74c8f93ae28e45284c8d89d21da2645c90b135328dc4d44c898e562162354c6a909ae17aa643c4c50e9d3216274878b0ed1320e496895994322562640c3d7067d31fe1b9822d06861d5463ec96318f729345034c79896e1d1263bca4b14a223c44748963132625cc1a0846302320d52638c59d18e131d615887be98e708fc3c6876898e30c0c0554c6f9156225a636c7250f6531ae15083c298d3110c22080aa98cf2034632c8a5112d318e07980f11815318606c8b3298bf25d4506ca27141931761de865898b7055c1e04c5988861b5c4504c1398262f52623c8fb188d315e0b3865298ab10b41e04c5391d62802628c2151699313e0768354989b08b41a94c4b8bde176c624cc3513a5311e3e98070988b133c5d04c4390f2225a620c6090bfe2fda61fc895078130f64738965068130ee4528c399002226261bc8d901aa235c0094c3591e2271a611c013042e308a619c683010930c62cc87bc985f2424616c07111fb236447e4c2b8fc21d42614c8d501aa234e4698012984f153c3de4c258026308e03888d3147623ea610ca4d12dd307e04b85b1120e28ec4e04c1d91e2133c503874e9837153460cc6d10c9d305e20d8886982b13a42ff4c1390b62f4a608c4b71741303e2a484a8981b21e444d4c0b846208cc604c013012e235c51e8908980f242404b4c058f9e2f42601c8e91489300625287b697ff13143aa4bfd820a180a5fdc05705112fe65ee877117d52fde5dc860b17a5) (ReplayFast.packedGroup 6 0x179e17184668237088c3b24001953225fc4a8811b0ede0dbc0718d1f13f6280447888eb140e27340008a8119c6179c3068a7d0f2e1e2c5368a8d06e61c8c538875511bb088c1b4400181c6046c0008a6911ba0dbc4738a891a3e27ec4788a4b1ab6180466a8a710d2a2a841a5888891cf347c50088eb139a0dbc67b860b0c2e2a0453e8d5b0f2e29c41b98a6c91bb1dbc018802b0c1218c43178a7d1512239c671411b86de21cc42d8a9d11ba00045348629150218243178a89023629e41b780e3193e0f241eb8a751ac629c41a583731a2a29b45508331085e122a4a8c97f153225441b7837114e231dc69a8a8082370f7c08d4d3590b62a741ef8c9f1512230c46e4d09995628fa64fc60b023531de0008a6901c6298c52d86291ab125fe54c897f000229a46848a8118ee327c68f8a0111d625a464b4d1f90b6347c54e4c9f805e00b44398cbb1a69239e4e489cd11ce23ac4d78a011aa2143263bc02f005a0e441cb839914e229e4536834312ca239c4a48c77193d34d63048ce2993f00bc016834312d623b44e7896311e228ac42d8c9f153a2a2467188590c1a1c943918a7d152234d45464d73900231ba69ac7cf152a17243ff884c9a130004534802f005a18a4684887310b62a741a1896911d6280468fcd3511b934260008a690c52038c017802d07220e5c5388a790686258c4788a4b0c02327c34a8a8919aa35e45504c77805e00ac3b78d1e92ff2a64071897f1ae62a2446388b9118622b453c8a9d152a2a84684840318ed35ce4a88c9f9ae6327a66fca43129125fe0008a69005e00b41c88397073221b45388a7914da0d0c4b1896511e2239c5258949132a25fc550841119be221c111822d0fbe1d94546497f805e00ac4558a95062a09841a788a312fe11826bdc6a11af135ce1ef866f1ae5354669a8d509ae700bc0168d729af310444444d77991e17aa6baca3913ad359e62485ea9aab29344e94d45986a221268ac62f1a2a2a2268fcd1f04cd350e18a826a9a7f31ec4fd4d358ede1e146518a8c99d307240a2498d812e10944868a1913193216267874e8003000454c497f87be2a72488c913147624c22bfc57f1aa92396018802d19e9000e04b88e512210006071800319d203b45388c8506de00041bf8a791ac629d46b388f112fe216c1b38a9d080634ce1eb83b09a5f281c52689ac9a2f1a5c3204d0b88060d9a674ca810002038c6428d0b0c4218945448a7d19ee27341ba838111d629c45368a0119d22a343b98ca29a170dbc6ad837514e1339e4e48a4313e1338669a89b091d3259c1d888e9130532160008ce698ef10441b38a7094c3218c1b3495194f222ec4628a9d11bb1f3c54a40018c1e000208fc167078d00060008a98823b23bc4a840019502047c30480e3000229e469f88dd14e204741a78d0a91bb0e2c6ad411d823e34fc6428cde80032a0408f860901c629840008a59023a29c46ad838f14da18645448d331542345c20181ad082603e448b88dd06da242c111809718ee15e466b88f1149633845468d2d8fee2212670ca6314b609346704d179a5a345c5464d2d8c12180c2748d2e929728e44a54d178c12356c1c78a6d0c021a543ba8ca3111232ac4fd4ce199c202aa63bc02f005a00ac4a3896304c2115c1a3411d9502047463b840308222a8444d86c31a8531de0718d2d023e1824071885b0c0231dc54e411d823e047468b84111a8a2a826b9c3471ae3300c43b4d17805e00b46b88aa11a2e2a741ef846318d20d1a6b8c619151222e44618a9d1a122a526b7c4e90c05328e018802f1945300e6018966823719bc64a8ce280cf300c4e5400381c6046c00180ed14e2183c033836f1ace23c4515838114da0da41228a8d0e4621626b6c7e51ad71c8c3a74d698e461d526b3c9c719c5359639187e50ee21d426b1c42906cd358612287649abf10fc1e049298d422222484c9fd1291236636a80699036225a032c4e90ec5000e03281a700022964484834901f2245446c892902a6046c071800308060ea40348cd31abb0dbc1b34d41910a33c665589ee99a700bc016802b02560d1c377ccf3123901a607189091532000c201800100ca069c52c834901f2245446c892902a60ea4540802f005a00ac304811f068e259447389491ab60e3c1c58a6d14f233c45508d41151a1dd4133800584460db2001ca9900ca069c0008a5912120d2407c891511b224a40aa891711ba242c4dd8a810236038c018802d0006019c1b7837f14f2356c3108a890cba17844e389c911e2239c4ef8a4b13e2334c0348a61000a296434d863f0dde15ec04b853b0fea22326adca6314b63566300860306d20d9c0e2859b1a970bfc0554d3591d227ca64ac9cf10ee23b45234c35986a292a033c02d00563252001ca9900ca069c0008a5912120d2407c891511b224a40aa8153122e237448589551502046c0718a6314b6182408f800307161804301836906ce166c17f84330155000e540806714c2000c52c8a79192e0f2c4b1896511e2239c4bf8a2b149626541d7845f05ba025c14e8d35154235046448a8c9a6b1abc3f9888c98d333cc4ca49099502046c0d380e314e231a453c8d3506960d3c4848d4b1531355e37a8d558b0222126a9c96311e2292c4424d4b805a00ac64a8a791a1700bc0168d0b192625224c3c98707d1342e3048d2f005e)) (q (ReplayFast.packedGroup 6 0x27fe51c89fe9b332c6c42d8d98923f28e448f4ea99d52294a6cccd9916362c0c03980770c421a4a755c4631a6e0d526ccc6f916062c6c30080e31b322bcc58f80bd017201cc03b865b0d261c7c45688c716462bec753c4111c1b36f41b88eaa9b332c7c5818b1b0df2196c75386e10c42366472388c715d62bec42f83df01b20dfc6de8a451472259c1a38e0d0416379c5774e3b8e461dd471d49b1947226c26e0c0bd0176214c3ff8dc09d5b1cac3f78e289d5729144b9835494031f7c5004979933a25e2754ca0d0e9d3a9e03980770d25266e01180cb13353a96201848e9d47204444b4ea1896e178274fc39309113a7610a8342999322946644e9b899e3a662f5874f1d2f28344ec4e95817a02ec72a4e258c223892749ce1f11093a4605e80bb0f8a21443ff8b129d1f230c7294e8d847e1d92745c7df0f6d3a2620183649d0f13142f54e858a621eda741ca53106e3a065138a249cff133c73ec5af0a0d32de45e871e939f273c65b83409cf7102c4434e798fca133c73bcd77110939d607683791c0e1044739cc4b06a939c658d807700e6216c3484e6f9842271a736c35518c60d4a485c90b012d39ae45f88529cd333c43784e679152360a4fbc9f913ed399601181671335398e0eb8e071cb7396c3784e61915e02ec05c84351cbf0e2c2484e5d87ae21da72dcd5513dd380e7018b129cb3081c15a4e57910a39563ef88529bb71c8c6ed4e538f9e2c5a728c877042a29244b6833e9497292c5268a1e9c9f209c3db4e4d9a1221da57bc42915ed392e37888771c9329044f84e47817202dc0828e4587220512721c7e11c831cac3a74e3f905e1bb271ec0e30c0538ee10a87449c7320e43db4e378fbe221271acc7b138d322e64580969c6702f405b8e3189d21e2c312852c9c5f1864716c1d70de138ae06c83429c5308b43a84e278c2e38962d786ec8df3370c37c4e23845a21643a88cd999b228b2710c4111a8e35e24b9ca3912e5387e5288e1d9472282a70dc215067e32b463c4e1994aa385e66085d89c2b0d0c2ea87449c2704141c481449c2304140a246f98df201dc03986930d721a4237cc09d0132384437c86dc9c2301dc0398dc30d261af43484c4b93b627e44bb49d393aa290c51648f1899e12dc476c5eb1892176237cc6f916362c0c05b8c4b017223b40a28aeb0c1e1a5432d807700e6216c349869101b21af42ed8b23138e23c44e98a4b1c0e2bcc1b38e0f88062222476cc4b16061a5432d80b9016e01cc533836f1c1e2bac09f8399072e033c06f8aef15f6008c70880bd016e01dc5338e0d098225ac29788ed15fe273c30685da9c232c0c05e80b7013a2aac03b8a67098208541a1896b11da273c2ed860d15fe1e2c27c85269acf359c2ed4e0f86de183c06c85db138e273c47888ed13a625ac7038af307160e3c57d8aef1c1b216c58f83df042a0d1a6a1c2151a85312e03b80731896370c3494c4b9636196c34a86fd01c62c0c7068aeb0c1e03646254e0d817202dc0398a671c1a03f41c880df028d38360718b03017a02e405b8099155601dc5338af3022a008401180c70196051c1b78399072e2bbc57d8e0d12ee23b44ed85ef0bea18342628aff0982149a706c09b00ea0d5c1aa822d080610442028b0f16462bdc44c83c710220ad2705cc490bdd382642a8b169c0f03b42f74e05938e03b447889d30bdd37ee6fd83409c0720044294e018c1202f405c88ad0c561c7457f865b1bff12dc2ec4dfd817602dc1c78dac9bf735544b14df98fc622126fbc7df112d37d60e686f49be7092c3b64df184961da24cdc5530cb123be477899a9bdf154c32b4ded899e37ae3f7874e9bd31a844424de7817602dc1c7828c9bcb133c3aa4de38fde1d426f0c25b08c1377e0768ddd880a0d526edc22d0ea925be4b78a4d1235140e2f88503024d37660e880d70249235e51e88d69baf0754617cc2f012d375616382c108d1374e69785068a731ecc2ae85389ba3073c20784669b9f035c1a04dcd81b217726e5c3cb08c537263c787629b8f09141b648fb91f601c246acdc311a9371634a871c9b87216c58d4dc18f8a2c4a6dcc0d90bb523566dc8b1291a723544694dbf899e17aa6dec3df10ed36ee06c83409b731f1458f4db7812e1fec48789eb14350a5614a82990c8218fc0a681510a6e14cc61249b9947626e21fec4a50ada13021fdc3fd00fe0fea6dac7230e4a2f743ff8be49b6721dc51f88f11496305a6d8c343068a0dbc1e484929b5f0e1c6d6c2450515330e1fb8cc29b57202c12487649b530e1c1b24da789d22ea26d2c1e70d121c6a6d1c897113610e46384da18f061de45d484e917b931de2788c769b3f367c5d086211739367e312862b176136762ba84c09b37202c42a4d99817202f45818b0b0c421c7a6cbc781175936561c0804f0255364e6c88ba30f022d3a6c8c7730eea2d1a6c7c69b178d363630085110c0d362e0da81c1091d30ce3428c329b1316642c688549b0f10dc44fc80f113d361640685bf10a9360e21a889a9b030e4c6bfc1e9028935f6316871e99bf139c3b1496599be25926adc7870ec9356611182669aa31e2442b4d358662122a68ac85705ee213267bc23d06d133563b787689367289c4d94c9f8d8213943024c7790121d8a500c2230ed925fe262876c92a3088c1a948eb883624a2473c7c51521) (ReplayFast.packedGroup 6 0x1160228026807700ec013499194b6009a051c0a3004d011e023802680e3264403840139322004a04bc9eb012d23864f588e0927327ac49c48f993d623e2480ca191201238e50c88e291bf286446f49bd943226f246dca3711b5245e51b891691ef28dc47b49e1947a279a4ddca3d1375255651e8954931728ec4c549539476254a49fca3b127d244e51d8912933f28e44cf492f947224ba4efca431d91128652184a08403290c10049db948627824c0ca43130124f6526893c921b2934486499d949a277a482c99d120926164ce8984924b2674492490f93f2243a4d2c9f913c9268e4fc89da90b328d442c49a1946621624cfca2f10b124f65158858927728c442c44a193421282497c9a30941243e4d284a0921b267c250420192760802482c93d040106164978184812f243c04b4901921a025a038c90500e123fe47f807091c72404038401391c6004a470c8e10025237e46f801291b7236c0094e1b8f02386a631c03f18c5302e0208c0a9db7012c76d4da38096368a6ecc37f1bb134e63958d389e4f0e647934ed980963b6278cc3991e313df61c48ed09b0f22cc6c34da59182369207bc03f01ed0c6e059831a863302cc18c431d81660c720ecc0b103b1077605881dc83b702c40ed431781660c5a07cc03f01f103d601f80f4846f010411b4235808208d211cc0410471136602184d889bb010c26e44db8086136a2d8c0b50b61014e015805280a300ac02845b5816a16d22d9c0b50b65015601580549e470b3c7914f7981763de2723c6291c8d37f63c68dfc9b3b00e46ce45d1817a174227cc04b09f113ce02584f289ef012c27b44f5809613d225fc039097d0176022805c8b9702f42e545cf817a173a2e6c0bd0b99037e01a80de866b02ec19a433381760cca0f5c0b903d507c605c81f080b3011402c405b808a016a0f6c0b903d931c60258c70821f011c0874111808e0442089c047022509560248254849f01241274115808e0452070c03501c10cde05d8336844300dc11041ef817207ba129c04904a5095e024825684a3012412844c18072130225ec0390979130e01c84c2843f00dc10f421d806e087210dc03704353bf605c8efc9e4b00d47924eb18ada3ac21fec03907f93dee31085fe9ef30b3419b4f7783ae0dfc2314f7583321a4c7b9c08308013dc602b81449edf15343274f6d855215343de4f6b89e21db2644c71d0e2e07a431b4a2d948628b46444f698a9a1eda7b3c1e509253d962cf859110a93d8e427859310ad3d863ef884e9ebf153440987b69ebb15342d04f5b86ea313a7acc4e90c0d3d5e02b81469eab05941e04f53867e259e51c89669427290c5094f51830e12327a7c1bf07813d362e3871c9e9703440924f4985520efa483c907012d3d1e35e889a9e8b1a5444d4e41899e39027a1c6950b461bd27a0c6751e7f0f9c43b4f3d85de0bb41a94f3b88463ce635388889e6f06041a0490380e227ac4814a278d5617aa389c71310ad28965128a2713e93cd60dc84909e6703b41ba8357189617ca798ca4113a93cbe35c85fe9e5b0cc43ca884e91af235c0094f2b862e23f603888fd12bd3ca615783be93af28e44eb85ee9e4f1e5c31888729e4b03240c480de9e47081410f4f2180ae04f278fc4c50a593c7610383be9e3713143b14f1980ae18c40a24f1799b60d5a78ac3570416088c1424f138fbe2282788c7df0ec53c3e3b4822306ad3c36118872f0ea13c2e2e288569e131e5c31288729e0f1fbc4424f0585620efa781c4e10c053c0634a85fe9dff1b344504efd8366061c0f64efb83921bd277cc1e302ca071a77bc331109d3bd64638ef38f2e21ca778c5c910ad3bbe17c87b89ddb09141b24a0b9472282c3a84eeb88360ec2774cc17110e3b9e2058b5c889b092c1b6444b889a02942254ee5948a27cc33a887702f61bc2771c4231dc31ad44444edf81da18542f84edd969a2f445eb8b7b062a102c2304edb89e6163c2ce88509db310f46384ed78d0e1a240424ed58d3e1bd42be85ea87f3020404183f89da7182c2ec4ed1886604041b34ecf96fe0f445c94ecd86ee3b2e20283529d9328b442c4ec7896e2e7a6a7cd4f0a11352e0248d4a9d8b203c22088989d870c9c40788549d83185c6ff4ebf842a12dc65e4ebd85ea213a75dc2f510a53ae622386d711353ade56f80aa9d6b07043034eb38e461c945ec49d390b2274c70349099212099a66cc4cf0ee6216466c874e920f28ec4834eb1894a154a704c85913a617aa700c6971d31366604b80f5121a286448c4cbd8bb232f43a24cb5887e0db260ece970bd5281e3b884b70a0e32d42ec49c98232176a46ac8a3112d01de6cc89c9161e1be403980770cb6216c58f86931d1e23545918723017a02ec05c871f0c122194317862b15d62bfc06c84cf0ee6176c4e38a4d140e1d3c6b687df1c11235639180bd017222b438f889711aa18ac70087df10022bfc4e38b170efa30724e4c07300ee272442d86929ce30ac43de4aab8ffe21424e4c9c9017a02dc533807715562bfc315852d0a5e138c2604aab9b322354738867f163e27242f18aab013a13ec75887ff1ca5272e51c89ca9d631d8c2798eaf8a9e1eda4e4c785162e27243e78b1e93931e2c57f878511aa366473886f90cb619fc5858611096e17644e48a4313e23abc4518ea29d5f2c5c59186a11c4d))) (q (q (ReplayFast.packedGroup 6 0x2faa691c2e91a453f262cb8eb0922324447e48bd2a0cf13a43c390658ffe1d8a7e4c9111f91418e4c28a56922324445fa905590b62fca7e6c2151f99410e32e8619197640fc1068211138e32cc4ce893d13e2190431f86ed029a054424f85591849244648890552085416e338866d1859415682a8bc917e21a6c82d88891ef2100c20583a916de2e6459e838b2045416e34d865d153a2b84829ca51149e29544e5899f13b627dc8295055a0aa416c34d905ca0c31f9460b505f9366248266dccdb1f75416e82d905d90b62f1a82dc8890816100c1d2885b1f3a2e5c1d49059a04a2cea1d4c65d0702036481f89c713a226744b6864107520d0282bc3811977036465d903ea0ab29445278a551396276c4fb885b15322b745e3865d0d36267c829d03f20a3190431f814d209f05440a7904d893e33ac392872911ae004c49989bf03b21bcc2ac857b0a75412e336902aa0931e0463c50479c4e2ce2822c5af0c3a1bb2821cb5710b62d52820c105028140fe30c8db8a07b0364592503b8e8a301c2b38c2ca0731f740388a16a06f2c345688c2ea06b166c7be86da89ff13fc27e86eca0670414300503183b21bda817c22b044e3022816c5a30dd9197e32f902b8b521bb2814cb5520162faa813c31508c140961c49023820a0d9a810c3d3203f084419f501d84d609a40fa8238a0370c5441b501999ce176280bc98313c60a541d750158c1618345d05013991e2212808c8ef14ad403e7bc841b06e608b46a3500d86ee0d4a805c31506fa1182804c41b06a9401e39590058fde400e4ef8a4f110940062ce84f29fff381c5b54ffd8b461f7c4264ffb8b1e172a7fcc41f083a30ba7fbc0e306cd3fd60a88c249fe70f4c47f4c8b8086107444285891916136a7f8c0b501621bd27f6cb8510b62e0a7efc7230e4a2df44088b7e922324447ef8bc717a61a5c5dc4fdf9fa23f2434b8fce960f2c1c00f801b003a279a488cfdf17ee2ee45e98bc712222d527efcfdf1fd92aa618a8aa89fdb3f447f68fce9fdf1c8c3928bc110222f0a7f6cfc912223f827f5c7c117d93fa646d892a9fcf1c8c3948fd49fcb10746cc4fe3922e242a7f0c85b16ad3f7e7e8860b1f913f767bc8fd793be293a7e4c85b17a9244632e8fd713aa27c42f585ef0dda1bc42be800103423f241b9837d0702244432089e313963f4c4cf4911834205340a881d9122203d27e4c0b50afa010c10a8fdd0e4e1ca47e989c713a226744b686410c7e0cfc0a681510ab23f227e9c7290e4e1c8c02185d90bb612dc06a8fd29fbb02d410a899f134221644f18cc112da190431f85db1f760cfc0a6855901b20f4c7edc1d91fb3238c49b4fd78cba32cc67989db13be338c2ec85db1f76190431f87230e4e1ca439284b70972036c06c80d5029e3f542f58d5513de1bb4378857b137b076429d89bd126d3f5602185831fa7136c00989aa9fa3216c5dd4fcf90b62f227e6ccb319e6277c1a1833f0e4e1ca406d80d507a6234c47d8fcb8cda12e42ec4fbf8e4e3efa7e4c3d318493f1e49881d89f8b197437686f10afe240449b81d902e205e432085db1f87272c4f14ceb88163eec67588889f8334846034fbf8e5230227dec9bb0a753eee1e58abe9f733ee47dd8bbf0d562ec27ddc69b0d422eba7dccbd7177a1a5c5e54fb785461eea7dacbd30cc22f1a7d9c6d50dae007a7d8c5910b3614b27d7ca9917a62b7458c8beb16761bc437681d3039a3eb62d685a7185d3eae3e28a309f531f145b44fa7837e05aa7d2cbd70cc22f2a7d1c1b903d93e8617e830104113e7e124876c9f3b2db45c18f7917e53e6e3e28be49f330ac43dc4f978b2e1eda7cac7870ec53e4e02580470c05044e0e181129f23075c3794f8f8b3613e26f1c72b1bc53e365e7866117853e0e7738f829f17102c20d8b5c9dcf22247bc8ee69f133de45b58df916d13e1e0df81689f0b1f145f44f8396e635e45ad4f818f9e3dfe3e28be29ef3106c4444ddb96b22f846ed8b709e47029436e4ec98146027c36e4d6d8386044267cc1c302292b9e05b805c87070e0c5a0837916490e0e1c18377164d2b8e01082f9056601d400d4adf966203b45b14adb82160d9a56bc33515a70b343dc4acf93ce198451b4acb810205a2563c04b00921db210dc20504352b0e10a8c80957f0df455dc215067d2ade202837708c12ace2a784a8955f075c1c1846884370b3c10d4aa9880a0ddc1168a8786a634dc23048f18c1a23c2533c7711ad9009e54b802694872a0c5214a3d94f628f251dca73147528e654f8a38946f2a2c51b4a35953628d2519caa3146528c65498a30945f29fc5174a2b94d628aa50cca8f143127e653789f893d729dc4f549e7950e279a52fc42919f102ae53380aa93cb29944f240458066011201dca5d00752646014899094b700dc7914a4d85e23de202ec03300b90166019805880b700cc02d4053815e014a028c0af00a10156057805480a700f40294051807a014202ac03d00a902ae52f80aa803f007c055401d803a02aa00dc01b0155009e56d802694872b1c0134a3d957e009a51dcab7004d28e65718026946f2b3c0134a3595be009a519cae7004d28c656b8026945f2b0c0134a2b955e009a50ccad3004d27e6559802693d72aec01349e79596009a4f2caa9004d02860508026813f027c013404b8096009a024c049004d) (ReplayFast.packedGroup 6 0x42de58f8a9d153e2c745708403083e10741b2836701c617bc4ea8cf313be0d1439487230e4e035446b8bdf216e301a7f2c41f1fc9355e5ab8fcd17e20dcc5b7837d17320dbc58f8a9d153e2c7457083c907aa0f4c19d90b31efa2eec350860b1aae24a452889cb1aea267c2ed85dd0bd617bc391872720b612dc0718bdf134e136c1b490b7849a42d6125857920e5355e30586a10806107c20e848d06ce072407185ef13aa268c6aa8cb314aa27bc6ab909e9f9b2d5c5f88fcd1732102c7dd905592c633cc655892911122eec34a86290c02335c0828b6e9f9b2d5c5f88397163e2a7458e8ae120aa428c5dd8629216621cc5b78cd71f9a277c30b872317561e2c5ef4cd792e2293c1aa888901c6335a851c60b214624a2859c3970c5242cc4395055953a2c745708403083641545b78bbb06ce1a8430580e31f9a27542f750b39efa0414300860306ce0da4365875f0862007412850558806106c8118b6e80db24440369054a1570f2c7bb50a9973610145b85097939e176a036c85b00da2d527f9c1051add01b6036836f10b60dcc1be838116da2c6c5cb8b3b21523fcc3048bf70c2e429c0828ba9086210cc30086030d96138400e90b69fe72db459d90ab1112294458d8a9b1fe62ee40829025216a10c421987df06d242cc858824b0c0e1b2c8394ff39112293c4c08a511aea272c59d8b1915ba2c6c54d8a9916da17bc4cf85eb01c61c9439487230e4e2f945ee90b9212e024c0d380ef1fa60ec446d86710cda3fca85cc2db012a3f4c32d8f7d06d2092c83988131f2e3dba84bca51133e1c9c39189cb16322b7458d8b6d212e416421884330af23ada85bc01b146942d670e89cb020a409485a8ae7175212dc6ff865b0bba21fc067846f027942d63138d6f0c062f7426287751ad535be3138d6ea1572c6c54d86950d4220cc5dc8431086604143038601098a31c43048627175242ac528888706d242c4859cbdd04a21fbc00e820717ca15343df50b1849613c483950ab8f0212dc4e589b11bfe1b9428350a996762a6c5b684031066429c84b88850fbe0d9c1b280e3020a03f45dc85ef13aa277c392872317ca2f741258eaf008d429e8118bf6a12f29446ba8b6d167620cc8128bb920d73fdc2f750598006242c4d5891701ea035426d8e0b896e1772419c6a120462ee2036c85b212e01b45aa45a9815e02cc135406d8b52100c20f841b083a2db40368bf70c324162036cb6d16362a6c10a90a5216622143ef806d1a5a1fac3f98bdd17d62f943db8547198621fc3428c3320d60cbc0708389091501b610a90a52166221458c8add1532241c04b890b180e251450d89171c1625a44b1896b129a355466089f700da17ac49e87290e4e3f4c46d905b01aa20ca036cb1915ba025c50d894516da2a645dc90a900da20ce2ee893d0e4a1ca4391873504721fec188826280db241c4e088f3180e416c84f90b11bfe1bb403680530b661dfc419826a9c172db458c8a9920f240841a190a7215623ec06a80d9177212e407a8e0b1da542ce5b68b1915ba2c6c54d8a990d2a1a943508bb92156258c64d9025167642c415c83d31866194c0a482bf076542c6603905b20ad42ae1a190a981b241622d4c2150c7616a43048bf70c16185c30c8ba9167642a444488870d2a1a9c35286010bfe041426284e916da2f7484c87750e460f541e98c7f16322b7454c85ff215613a44b88bdd13fa1dd481d50a98c122944527897313be1c8c5ee84e90c06038c082835516d916a610a90a51112221c49486950d4a1a9c85485a8a15f052432945a98b5225ac6608dff1752258c61085db21572ee458c8add01aa036459d8fe30c4e426a2d4cbb916322b7454c907920420d0c06a80d9167642ac4a48971135e3f8c5b681050c02181c31384c5175212dc3c085070b5230b460390ad85c60bb413150ab96322b7454c8fcca1532c6456e8a990cb619c433686530292429c4b18c9b07620ed41e982e9185d429e32d833f079221fa852cb1915ba2a64851cfcd149d42861e481490761427e4838c0711f6416c84ec4b90bc1425e42d9097172d12c625885d8a12f102c1e58f770c76216c5aa9091110e1f7c84b86a10d4a1a9c34a909d067e258c6798c9b132a0ec41d7846308c205240b882e901620c1c18a830f17d62a6456e8b3b17724264429890716da23ec32c81050aae16346c685caa13b216c10a8b54a1332b7458c909912c6308464d83551fc603141d85099a0f20d0406a8add16323f8c84c89709fc70d5479e8fe301ed426e8198b6ca13326041d88d23075d425e31d9091111242562058b96a12715fc3765091972e423e5288967204241e464b8a5711de293c4c0840b079641ec23083b1075e0cfc1a0830903ee03540aa8add125624b446d8959211b1cc414e508b81aa1772723caf315d6391c58150898fca2e42641c15519060a72843c39707162c9a842c2231bc5420e0d38354a1033fc47ed86f08e631cc44cf4f7781b23ddc83fcc69068141f615387b8a0f70f2c0e78462a0f30f5483bc0db06813f0652b88ef149e2604528896708160f2c1d883af06821184061815505ba3f0283ac1b9091d41ce00f801b009141c66908955053a0ecc837c0c302a941b6027850ca077085439187f9207541ae61987b70f72192c2a6854f059a0a8c1538ac70036362c06650698f82)) (q (ReplayFast.packedGroup 6 0xebc33b86790f5607fc15f890312b60a723d8cacd15122c241eb88871a3a240404b8907125a256c0358e5d0cee19e43ed88fa80d7291451f8967133e326c1d883af03fe1ec414e806b0422055487fc0d5068943f65288a4f12ce29044c09079204239741d8867720de43ee49388faa19b0f5c4808907125a433472e86770cf223ec86ad021057e327664e8962a19b291451f8967193641bc1d850cb8c760f5c3378e5d148a28fc4b38c9b19560ec41d78887111224a417486950d4e1a9487990cb0c12185c30c90cd15da2ac45a48b47120224b42ff906f09d20dbc5a788730fca1e445a950cd85d229144b38a3f0c760f5c866836f06e60df486a8ae9155a29a46038215068a03544f650d5a1aa2d74876d0f5171543361748967067e4084837820d125a267c4ac87b10539432e3378e5d147e32ac44486a50d4e221c1eb8c9b075e0ba41d88a4713ee29144e58a410c76239486b90cb15da2ac487650cb9396435c44486a50d4e1a5444382e91252259c31d90cb06e60df41c090cd15d22ab487650cd9c8e435c31d90cd156a2bc4480892d02aa43e610a90f781b60d12866d0d70c76433487a8b0121db240449690eca1eb18a481950cd957a42cc56250cb9396435c44486a70d2a221c174892912ce18ec19f907920420d04837820d01b224ac49690cb219a2564314829d19ae18043988105156a236a879c6a50d4e1a545aa909b8cde397452289670c760f5c879860917ee186456e8b191676301c690906f06e6426a837d07920de0d02879c66f1cba29144e58add1632301c69090d721db0554872c0db0bb5435e06a85daa14f01b4201841f0836107420590a721ae2c2c5a68b65171e0e2c8728381166642cc5d890ed0c12405443987910f160d945e88bcd044643c63918d6521df283449d50ed96662e3c5b2838b21da196c33b867916662e3c1c58b0b15162c245448acd0f8a1f6c5e788fb120e15e41b383651efa03f436e864f0a9e011c123801ca1db397452289cb133e37fc3918ba1179a43ae318878b10e543965c7838b169a0f5c872860910e61f3c5e887910f0a2e845e690e98e46386a872cb8f07ae439459980d90682258c4b58cc1127a1ce42ee50e78f2221ca872cb4d16162c245448acd1586258c4b68d551956292472e86770cf21f6c47d890721662ec4689c6b31a25438e2c485eaa1b31acc6bb8d2ca1af102c20e841b083e0f5c3378e5d148a28fc52389cb12ce32ac4fb90d715de2d045a290d921c2182c30c8b4921662c92870cab115da424c483897b207e0e1286cc40b168a106c5a08ab114da2bbc576841d083e0cfc83c834101aa036459290d90c1642cc5a450d99956083c10b90c0a1af19bc72e8a4713ee28fc6558a4512ce102c20e841f07ae434c1b790d7042a0d1406a90d90c12185c49e887317121c8c3c58b90a1b329e455e8af92126436286bd0d307020dbc3378e5d083a106c20f90d70c12182c30b90d5165a21cc3c890df8f9e2ce286ace470c1229144b389ff147e0f5c10a8873068a347c06d80d521aa24f4045808f21bb1ca439390db8fb61f6461250d7a1a60e043378e5d148e27dc51f8cab148a259c4e5841d083e0f5c472909321b62ba45568c07042a0d1406a90d6a1b728fc6558a4713ee424c5228d7512ce107420d841f042a0d1406a90db0d4217bc7f8803f1fc9436e72390d5948a43545628b0121b3301c86bc911133d435651f90b3156a2bc44f68c06a1a719bc868ce5d148a433e4b38ac2a19b2b1458090c0a1972ba455690c0a14f2d548538bd2a1930a741d950a78816107420d841f080621d41d2866f1cba28fc5238cab13ee43141b7838115ba2c645cb8b6d1676429c41990c78de2221437681c90b021234248890705aa24c41ff816f03b120ce2018832a18b19bc72e8a4713ee28fc6558a4512ce272c205841d0836107c20183d7067e41e48108c970682083406a80d915ba2c645b68b3b21822e5c861c389214d43066ab90938d4a424a6abc9071aae301a85fc4b70a1142f63c38064a177151c77dccc310fd355e47d84b111ad304e274876c93db24f4488c7290e4e235a35bc6a10bdd01b60368c12861f0df41e5840b12c625ac6798c9b195633044ca83b1075e221c444846308c206ac174858b02e20c3c4838003126223ec4f681db0d6e036430785db0aca1772036c91100da2d5c5fa8d57167a0e0477d8b99081642aa77dc2151df542de82d903e9df703641c08bf11df60d044b5892312c632ac4b4894d0c3242dc494888917761a5485c8d95024a2eac07186250c0142e6373905681f3031407c50b787022c7c54f83a50806106c5b7838b06ca0d9c11180e3024a07242468491060e0b54179826307fe1dd40cc818b17be195c329824b0386165c83946eb92d6248c66089691366036430c804f096e37fc6ca86eb0a193bee10a83d307aa0f2406c83810c322a7458e8ae1068625a44b1896b129a32ac66089f71df624a4444888717761a9c35287df213e1fe43f682e305da2f7c5f682610f0a013c0328baa9df72a7458e8ae10806107c20d841d16de427c1c586a50afe3bec2464fcd840e0aca6abcb57163e2a74570863b1f9a0dbc1b9837d16de2fc45cc8d5721663df45dd82150d42182c85b892914a2293c4b38d75133e26041a285ef0e521c9c1d880db01aa236c0d3892b02a9) (ReplayFast.packedGroup 6 0x186406c903113e62a647d686f7042a42e2818c0b5016202bc37b812b123e27ca07cc40b17e22e5c45f8beb01f206164e5903e81f31a94353841d15ba242c48b80d90c320e04350834920620f540e99079030a25ac07c8923024940c63528add0f5e40c4860c21120ad40c654c8da18fa230b24deccb319e6435c8108343041a43020b8cb5500da26f4444840b0806413458c88850fbe2224205841d083e100c1a48bf115ba2cec5cb8389117e2fac6fc87eb17ca241c4988171139635d486b8fe5204617bc5dc4171930627cc37881d907aa05c468fc3b319730a3c3dc49bd8d2a01b412f9031110e097658c825c84bf182468f8bf684bb1a8434a8cb912ce26c45f88b3b1772041430086070c4e13145d489bd07aa036c83c834506fa097c12e8b970a1622fc2d78bea937b32e44b38fbb19721a845dc8b3b0d2a041430086271752181c2628add15322fc44e590d713621a94353863b137a2e5c4f888bf13022fac3f68da10b5e301c2838d21096a055461683d3076132e63ef86a10d2a260c65c83d5075e0ec45f88b3b17720a3c0a481050ca619643038683094e16543dc855299732cec4f9899713061a94353863b137a0f2c1be846107620c2456e8c071a4205548378cb921ad26f63508bb90d4a1a9c34a81050c02189c5f88add172e2ea445f8beb0fda16bc48389bca1872e5c87e8b3aa09b2e5c8618b3aa0631a8459d8bb91f4b100c81183892129347e3008105167526f6498903092f72cf459588bf16710f661ec82bf075d1ebe20f841d180d1cce444841d083e21dc376909307b2158c617457b8ad6172a14ac3d103f3075c23141b1a126241c7a589310ac640c2036c06d07ae06c40fc8b5917963e9472e8a3f19361ebc1d883af029a05440a7828f1f4a397452389f7147e267452289cb17962c845728aa117ae434c399836f06e60df41c0899f16e22fcc5cd8b3f0862447431f82950a6215ec5f486090c16185c4398bbd175a04147f987910f7e180c2ce88268f5f2d6420187339f4a397452389f7147e267452289cb17962b945508bd721a60dbc1b9837d0702267c5b88bf3167e447431f8641029a05440a7857b0c16408c5de457b893e1bc437681d90af624c44de873311a507e60d8806d03f21ebc5a68aed15622d2c33091231cba107c20d841d0816291451f89cb133a32ac34d8885207e18fc2c2890712f60e123d7c1f9036201b41b983810f5e41345df8b6517a62ccc88e88890cce347a826d12316c62f1c598911d1f7f19bc8904d1f9a1239723d7c1f907020dcc0d8806d083e10743d78acd15122c245df8b6517a62ccc88e86671cba291451f899f133a32ac31f8641110a16140a88fbe8f5f07e41c0837d06e60dbc0d8806d083a107c20183a510ea29b43378e5d148a28fc523899d195627dc863869b110a1a6c4e589ff083e267c31f86410b0a1ebc24f814d02a226f4304861710e6347c391904d15a21e2c56049bd8bb21bc4376855f1379431e5648b0516c62e34598911d218e182c8118baea23b1a5487a8fb894db107420f8bc71f6a2b7458c869b1cba291451f8a47133e267465589f70c7e190444285850f5e127c0a68003120226fc49b853b03b2156437941f9836201b41eb9125169a2bb45368ab11696198434d91231cba107c20e8a45147e259c4ce8cab067e0d0444280d5133e18fc0fc911ca24b06c40369125177e199c8685125a1a601b27e3cff121261bc448381791f8d448e330869b2243397488fcd0911112a963378e5d147e32ac6c78888802714ec4df8071154a004a88ec585093e302288dc1a7018a055288cc7230eea1d1288bc1a9052125961089021058a25941355115803a27e2889d0230d9e1b2c2188eb6a223007451a510f8c52335a815ca4713ee1bc2339c6732055443606085ee9e9730b47a58c06a2170cbc42b51098fde2f72883c8851a5a1f7c5ee8787109e1d943dc82f3065e092c15951039266301c0ec85a50de941c620e841f07ae1a948384f4b8d4a424c2bf86731fb61bd23d5c7ab0539334e20e841b083e1a9435086e71202301c669892d123230b415f83b302aa03e47a55101820a050a87ec389106541c66038c2d0f9641c2865c96b1246049a853c20d1849263e06285ee884f08e41314291a0420d0447180c3125a05520d8c63b00da0f5c1488bd715422b945908b2316b219bc72e8a45147e291c4e58d75193627dc869837306fa0e045b88bf317362cfc8598bbd0c163b4c2ed90d7133e126406d81b107620ebc0ff88db12560554351819f0de106c63058427036224e60d186f0884f182c2ed80db1da6126486b842705ce0ecc0aa892b0e52236a213c427131e24e404b87b183b23b52148c06d07ae429c8658a8916122c2c5a68bd3052202443d8837306fa0e045b28b8f166642cc5d886b5220222223d8c7b11112433c52847b187ae06ac88183b085232f4c5a68b0b16122a2431d83d70f620b6c87e837306fa0e045b28b8f1666441c4438a51149e267c52089811cba0ec41d786770cf21eac147829111c62f3c613892d0f7205543de80bf0b3228dc7be801ca20f0b6c5858a8b0fbe1fb43fc8bd1179a1e143b1876504963df4839858f109943f65848a8907ae441487e8886a20b0f5c17483af2207433c4c147b1969a2c24544863b07ae1ec4880ca51149e267c52089811cba)))) (q (q (q (ReplayFast.packedGroup 6 0x13763508bbb0d4a1a9c4628bed163a2b8430c89bd110e1f7c3f687e500062f7c4d59059175616bc3c184dd135e33cc80544dd809e137282cc78b00c926f630c80d907021a845dd86a50d4e1a544628bed153a2c74570841d11061ebc82c8bab0b5e1e0c4de50598c4a17fc10a84c509d20d0c5ef8969141a299a4b2c8c517da115454e8b1d15c222247bc88850806107c20e8b6f01f21f7c3f587e512022f7c49b90511756185c4b28b3d20462eec82189f3139635d44cf85ef0bd6127482c5051963e2a7c3c587630eca138c273824b049a28e4839810706cd413e071904d86e60d52722c1050c523912821c5af0dea44840ec44dda0da142c25684dca01703641c08e9c937b410c3c185af0c3203641c089f3144620dc188905b0dee074c4de8c2d135e402a4b2c7830b5e013c30c8381110a1fac3d789652087259c4d88d8f201712d483649658f0627cc713896520b5369e3128c149b1f0e046e790211859348e2058aa58796402a536c40b1111237634a86a121ea2eea419d0b90c9d03e61c588bb16dd024e036809310ea232c22a8b5517a603e41b7838106e62db44198bc714da448a419cbd30cde397452389f7147e32ac64d8a4513960f5c4198889110e0ec41d78d1d0d2a1a9c174909a90672cec56e8bd30806107c20e8833209a3f1c2ed429385a21ee212ecf7d20e503e65e98b5507ae4314552866f1cba28fc64d8cab07620ebc443888905d243ca049cbd301f2294470e806d16aa2fc4691836f06e60df41c08b6d172e2cec45f80930d2a1a846c788331b4e2ee412f825d05262372049cbeb01262f74807ca4f19d31c8c4ef409395ba2a645aa8a5513ee293c4ed8093178e197482889de81271d1c59d8b970c760a4c5fb8a511396024c61bc67121c90a4e58d91132255024e59d8b1915ba2a645aa8a5513ee293c4c08a511aea259c5dc85eb0bde277c24e80e319d2024c690911b201e0f4c10883b3068a0a4c61b500fa0b63f62674c4fb0b5e2b9c3198ce90de9348e07c8b1915ba2a645aa8a5513ee293c4ed8a5112ce41e46918d8f178e197482189df0c7e413c3204d2381f229440368b5517e225cc80786950d422ee48948b3b211e185c12f8ba916da447420d8d2306a5423e03680f916aa2fc4528863b212222fc807912916761a845dc8695211e2c6456e8a991c3a42945b68da72186097446e912b820a0e2458d8a9b2046181c7be8369086242c2852c6a50d4e259c83c902112e6272c20d8353044a08a4603905b21ae355a807cb550c76424445f8beb14a238748958bdd201e1f945b69129167623745fb90a491bb0e245f58b5517ba1de4082872311ba1d42895cb5514a225cc8948b3b2256185c5fb911d175144ae8528b54812724cc4d3809309b544a65288967224b036474e511d9ade3fcc89246638cc64472893c72517c91ec63e08be4812729544fb8a511aea024c3d84fd98de21bb40d081d90b5a3f62892c0e320122db2890c5af1c4a05f437a511d829a190287ec22312fd43060278508a17306fc32b509983b23f1648089368ac31bd42b086f09f5f09343b64fa5848e0d92691c22d17b903e607c8bd28dc70d041d883af01aa06ac69140f980da03e46c78b550dc622241d48bc68dc71b8c645c65d178d1b8e444840b083a107c4428f7917e22f1c56e8b1916da2cec5cb88bf17d637e43f587e50f5e2f744dd84270c2e2fdc7f98ba8884f3f144f989f11396267c4ed85d90c7e12642ad853a81f301b407c86e316aa322c1c088890816107420f88851ef218ec3388bf115322b7458c8b97117e2fac6fc87eb0fca2f94603890b1a42416c4a183d304220c44810896912c6253464d8f3707660554416800d084d3cde3ef8cb89a3f0f5479b4c8b910a1f7c444840b083a107c2018f790c7619c45f88a9915ba2c645b68b3b172e413445f8beb1bf21fac5f28c071202348482d89371f4a0f4c10881d91772322c1a280d502aa3f942f789d51302347a645c8850fca222420f896312d6355449e89f70bd61bd424e85af19151b8e3718b5499a7416c60346e38dc63eba474c56918591b8e58c83810d4a1a9c34a865b0c762fc454c8add0ca60524371888721562e5c45f8beb0fda301c82d83d311d24082371cadd153219b433883810dc61a943d7905b07a640844b1896b1936248c669503192aa0a727d7c63b1b4e2c6435086a50d4e2fc454c8add16da106c1b98c1721320f2c1e98b9720b622fc60387ed17d5369e37386a10d2a196c59d8bb9020a194c30081491e4a189c5738fa51b4e2e5c1e583b11936264c1be84629b4f04141c4813d030b11ec81140f980da0e9407c8f9d16aa369c1c08bf116da106c60b90ab172e22fc5f587ed030a42e26d3cb190d421a9435386950c762fc454c8add16da2ee420d8373182e42641e583d507a62e5c45f8beb0fca1fb45ee89071f5a24c40ec81710c12185c6d385fe82e31bdc4f989cb12e6435c7f140f980da05c407c8b5507022224205841d110a186406c903117e22b745cb88bf17d61fac3d790c115320e0430c80d92062045c7d789f3139642da07cc0f916a9373e1ea8dce81f30e0435286a70c32036481880f9110e2fc454c8add21562e5c45f8beb0fda42e44e5896721ae408483c8343041a355a85cc9830d4e43043ef87e317ca42e41ea90c799720eba85ccadd0702) (ReplayFast.packedGroup 6 0x3e7420187df17ca0e2424887b905e22b5a890c0711389447659d81e916322b7454c86e10efe085439387230e521f4488b836f06e643dc3e98c2d11f623d44a089c311a6014c06a8db1068a0c1c1e48265091a08e420180950b620c2a87bc3d521ed445e8109079068630a661488faa20b0e048829129111144161c0910522522212882cb1915ba2a641c087df0fca1fac5ee87af01b21dfc10a834312d2258c4a69105177213a43b68223222720c413151059aaa183c2f780e713d9440e33285d8a1ff188c81950f98f421d8a876c40b204e404444450958a9a151c2e64e8380da3a0c814d09521da33cc4ca9028a1e70df45cb50ed9f762e5a26ec997132a264c4b389811956408419f83b109ba0eba813c3cb204d43860fd829ca19b187c60a5029972e0f2c8144e8391822fc2185c7ed06163a0a862c9f31dca19cc47d49c99aea272c4e485eea187241c485895d12864074852c2c506353a0e7418886844f1cbc1138750a0a312942b684bc83f3102c0fc406d80da024c5ac905117e642941be8b9b118a42e63e78bee9c93392437950a596b2434c5eb50a3a0563972828c09317ea216c828509b91ee23fa188c3110a0d41460498bf29dbb07540c086f081f31c8c5f0409380da024c07c8acd15122c245a68edd17aa0f5c82888c5171e102c1be90a3111234744439105213642945228a3f1492259c64d88ef20f20ec423181ab1f8b3f140ed50a595122c245668e5d0cce0c3c7dd50a386fa0f5c5288a4f14ae259c520898111de41e472e83b108c6199c33b819f0521426e1eb838120e2258c4b68c9b14920ec472e81ab0cce4332848c1ff0f5541be4b38340a0a303e45e880f9012601b476e90438f9e2f52818c21521fe244212ec90312b60f5c12e4fbf92c625b46558a49110a39743f588dd8cee19e446e4edd969a2c2456683a5117622dc5c78bd108160f2c1be8edd132e26544c98967130232ac810833f07620ebc44484dd9a3a221c10681ab05d2301c3f1903081f3024c03680f910ea0f5c26e8aed156219bc72e8a45147e291c4e589671aea326c65589f71f7e448c1d883af111224a468e888703560ba434a8b49180e3484837904316a623145a2817106e22c9487a8b40a0872d2c3ef81490fca2d3c82c86530cb22d1c2b786930c2e05bc86b81549f7f107c20d841d08162d045a288c516a63efc34a86a1169243d459280d90c3243841a04fbf910a389c3ef87e5168e2d3c82c878b1692410c3b144dd81f2024c03684dd22460f5c8288fbf0d2a1a9c35286a10cde39745228a3f148225cc6558887213601ac5748b01212218a41b98cd6a13700fc0208aad158a0d6c87a8ab480d728fc64d83af05d2025c480895b125a01aa7e3cc031cb913761eb8403083e107420584dd1f162af43378e5d148a28fc52389cb12ce32ac4fb90711656426c2ed8fc70d2a1a84876509b8722182c8118b8aa0e30e046dd44dd8836231426e86950d424144337909120e22ab455a90f5158942465748af121ea2c02838c41b0d2a1a8484783d71cba29144b390530fae397451f8c9b07ae107c06d86a50f5e348434d80d502aa0ecc5228967137a41c40ff899ea11f2dac59c90f5176d4156601834089bb414426e85818f9e2b6226ecfc1148e27dc26e8a3f19560f5c52289670cde43e42c05053842a0d122c0c88507ae259c4de840b083e08541a280d5133e244449987af03b2160437944dd8cde1372828c3d707023f04827ca45209b259c6dd4fc18cde397212ecc81222e0972754c7f7099a3aa469649bd805a00bc1a248dd8fae3fe226ec0b501621bca213ce5d1c921bb21e9c6611cb90ea605a8fac862335544d6425d8766083414e417186fe42aa07cc0931fc2024c036885b15c22c7407c8b9908160f2c1be90ab167a33ac34d86a70d4a1a845dd905511ba18a483c8b6f1f82305c66b89810dc503e654e8ae102e22f2434d865d20a6197434d88c517da115458e8ae111123de44428df90806107c20e83a916de03e43ef87eb0fca000c5ef89bf20a226f42134171918a2fb454e8b1d15c205c452889cb123e387412e86950d422eec1888bab0c2e0f4c59e88dd16de0dcc85243d38c2e03646ca86e7207d0c464628bed0c4a17fc26284e914ce2f7a12eca5513ee294c7408a4f130229446ba897308aa2a7458e8ae109ba2cf41cb83d304ba2b9c5d586170b5e1e0c713904b106e1bd4338830b062207246169103083e06842f78bbb0c520514082904d16dd09761cb8d7512e6424412e8ce917bd09763c5908f0f822f9c40a8813209e2eec305825ca09f3fcc6b7904f16dd097658f8a9d153e2c7457085eb214613141b9876916de092c12e50919aea100c20d8b6f20462eec1b3860b12cb038c2f743d3967a2a7458e8ae10fbe1fac3f687e30fca2f9c5ef8965211e2b9c5d586170b5e389c82586f50ce2072484c81a1033e17bc1d883b517760f4c147862912061efc0a2895b0a9e03fc14e81f31471423e3c590590ec62eec821c4c52017182c2f549658fca2f7c3f687eb0fbe2cf458e8ae10806107c20d890716de24c4811905117762eac305904289bb29444b3900a82e323145f68455153a2c7457089650d2a1a9c35286a11776137459e88dd0c522dbc2ff841b06e6305c82a87ed0fca408483c8c0717be3eb482d909909d205c44dec6171755)) (q (ReplayFast.packedGroup 6 0x102c47e86090c5e18843158b39176e2e9c83880d90d6612644b58907148a248c4988e5d1b2a19e40ee425d87ae255c304862f0c4218ac280882d04ba22245288a4f12ce35d45208981137a39743eb83af07621f543e1817711c624b41488381165e199c829429187ae26f40bb890312b63204106829084bb0f5c416825d07022ab45348b2f11ba2cb212ec3d7105a1b843a5825d148a28fc4b38cab20e22ab47f28b2e905b02c4574911715f91d2e016802b0002325c8658a6884bb397433383d70f861f5c41687d5083e40a4471825d126e00fc01e8aad158a07742f78129124a2772280c3d715b22a5458a8b39176e2e9c1c0907101b21264027896912c625ac49e8a51129a355466088891ef222142f585dd083e1074205874b0b12140486149578f9e433a12ec3d71cba1f5c3e1882d0faa10748208fbf0fd609748318884905b107420d841f1a3e05dc4b48963129a326c65583b3110a1f943f58831105a44e414e895b12ae417c04b5139841a07ec13150cf87ae2a5458a8b1711fa22245288a4f12ce35d452089811cba0f641d881770ad2238c49690cf06fa0e041b98b9516722dac4638667178a446c10a90b3068a2edc2e985ee91fb2c5454a8403083610742058b6b172a0e2c46388730ede0d9411188fd07022ce40f48491091a0bcc16a833491fb0854561896912da253452482631cba0b1485286790cee23f288bc0d920e21bbc6ca406b995601ac44350ed8f862f92864c3af0f4e221a829d11b0bdd23767f28a51149e35d452085eb099623727f2cfbf083622143f5905311ba03545228fe513ad42fe14987cf17d50a4614e866701220a4282fc943007a407246ec8dd1cb9414e1eb9052a08319e433b8ff89fc329043338e5c9b43261452447ab87124102149c7ab05263f8254fc5dd0b5733044d044dd861a1182185c37f1b750a4e3d5806d05260c2c42d8ae1163a2fb45cc840b07960df426e430b8d2a115442d8bed0b5608543bf830b177617fc26289ed167a0e0406c834312d226cc5068a6717be13a45d5804f0c3642fa4f6c8c703d20e5c38d871f10e615cc289858f0b99278628784a309790c2e46384550b561dfc10a8b1f153a2a7c58e8ae10d2a1ad435986ab179227841c08b3d03d21c6c38f86810cfa168c04282b9061625546d083d521ee258c64d8cab127a27b43e0912d0e52052c864430b980e1ebc18549e1918e2a7458e8ae10dc2417c4b1896b195624f466089230fa244b439187290e4e301c5ef88d713c203548768b3d03d20e5c38d88730cb61e2c2ed90f98c1a2eaa876c0d50c1e36e407390ed0249417e3bf8215153a2c7457083432272036460387af167a07a489e830a8b572a7458e8ae10dc2182431786210c562cf45dd8bab0932036435a86b314a244b46038901126e16ac4b58cc1124636e46ca817d03b916ae3c180d9070241e46c781dd0b5612d46ca905f20d943b60be867a9b9f1c9470d42938f560a4c42d8bed20522e6224cc04f01b20e044e5891f12ce267c2ee81270686373c81084b50932039c85350bb894e1654279502986fa43b2149c7ab00da216c10a82930c1218bc3158b3d20522eaa149cf9d042a2a7458e8ae1118e0a4c5288a4f12ce35d43e889df0e4e1ca485d911715ce2eac1b7838106e62cf45b781e9028a384c0718bbb0c1a17ba85dc215153a2c7457087230e4e1ca45ef91170f160dbc4394293918e0e944448f79110a37e42018b6f0fbe1f945f3838b17be0d941268ad70922122c0f3829307fd42561c08e2aa0530e0406c8ca1896e32827cec85b17d91eae3d58b549df71b1436090729d07033c2ee47ab8f5640a226ec4dd204d1eae77d8e8317d62fc4573806d1f3a42545dc90f90f421ec45d48783212a2ee458c8add16362a6c54c869521762f1c358913b0d5e44fc4b18c9b195624f43e8912d110e1ca43e98c071ff225541ea814d0f560eca89fc21516322b7454c83432272036460387af16760c2c0f48623227b168c38f513b842a2c6456e8a990fbe162c3f287ed17ba1d941118c07227225a44a69112a273408483c8da0a26f314c49d50bb8cfe42ea84ac6950bc61aac5e3867f19121ec484a864ea26b00f40209133842a099a898c0b5016620da896c41d220b1fb444345a9842a16a2845c1e9071212327cec06d15ce422c5dc90f9175208543c18b1915ba2a6425b8f9d14a227fc4b387d1220a31e287cc38106e62cec7098b6c9f3b2ea43c18ae700da0e944428f9d0fbe1f947098bdd167643e41c0804f01b2186c26283430a1226d44b5508b9752085458c8add1532183425b908b14a2272c4b3899f0fa2177487b87270e521f4c614508b975212dc3068b1915ba2a644448885083e10743ef87e50fd6301c5ee90f9098a17ac70489d5122232cc84546f9a25a02e405e86f90e4144163938729222d384e0f486231c253bee8148e8300da441434a8beb17e23bec5dc861f0bfe13142748bdd0e4643bc5334efb96362a6c34a86ab178e19fc10a8efb0c5a2cec1c080d90686258c49e872517ca42ee85d864e9df72c6c54d87170b863bea897c725127936966d2867f2256194c0f1816901963532896c0b9017a1c7a894c043007e17c288ec90711e6014a882ce8317d613ec03683a5220a2cec0f4912914a2252c4b3911d133d44ae33f86b90e3544a644488851bf2) (ReplayFast.packedGroup 6 0x5400c8897234b22bc51a519d94e6006400b8015233a469451a51a982ca19643da83c6a34f133c76f51a58872006400b8015115e226c34a86c90da61b5c0e181b915162a0c8d28a2b10b628e45679146a34b00d401983970279468e06c8c2aa33b467440c8a930032005400b880f22b54686217919f87de0efa8cec0ab102e2a4c00c8017002a20348ad519b8fc21cac711519985ee0cd283dc40920f5465e20f8f38a32b22a46d1519388ce05ec2305191914e225a0c1c18308c605f40bc85da8307060c0bf85daa31f189c30045018d6614028c6c6971c49462e40e80aaa3130904218836aa30f0abc3dc51859966277c39c85d8a3070d0c3a185e0a30310d46765177806600dc8bb517f8b9214ba8bec6c718cd450689f914103dd45ee8808a42a2f3038c0e4813c9d5700d40198147028607240718eaaa2ef0cc41465175901e20340554e558ec61da4405824e84d31c8c116835312ea25344d98a0d04d214343a883070b4639528b9c079006a00cc0a38143020607ba8b8c21514ca297401487d122ca31e28b7c7270e52234a375c2150dd60d0a8b6c07b006600dc144828d05e60cda8b5c019002e00543c28793143238ec4fc5101806a00cc88051698d72194c4f68d4ca2cf1f6c8b2c7270e5230928b1c7cf14712ade18a8ab6a2c326844d18edea2bf133c7214dfb8c1e03646fd8e069ceb183c73a515d828e050c0da81eea2b71f0401351598c16455e0eb8db919ce1bc28aac78b09e5454e2179151915e226a8a7c7cf004d453600c8017002a1e143c98791143227e48748a7ea29712e42598c24a29324f451f51478c16381c624903ea28b00d401981df020204f28a1c1bd089145060db889aa27f06e40f74d2f8be23a5c3aa43599a5e142a094c22d01da133c3bd804f1dbe27644ee894d124a25e4134812908ba0d6289ec7910a5d44ee26a84d7181144e685a8354a22f197481f51078c1e438606c8cb30bb943563078dcc9cdf0d5c73785dca19f183c06c90cb939e1772864c5c90a59430e25184f8a17f172439050b593be25c2852c355187b30f44b8508d87820b441e3508b87a22aa282fc2e503f60a6a829c1b903d5410621f83bea0632c2c00e801b146d40a63298659033215bc0424fe58e52267a611c20f18453a266b2888704463a2264bc72913bd30ae1eb8667212d27b60dd810e91fb0d541758356908709141c7828881a303441a046ef87be0dfc7a943fb8e5630aa02ec6ef07ae21d420e841b083e100c148806d074a23f41fd88c900ba182454c8a9b16362b7458c8b6d042a27b459d862d0c4607a41c48ae71752124425b878105aa0ca41ff8199032a04f4071810101fa210c6a989fb12c615e4106874493db20ac1eb840b083a0e0456189ed192d354e00e801f008d210e5dc8ba9119235542f785f10d2a13142678c8917ba2124421876280bb0a4403683a50dde21d447e83fb1192106c20186f916da017437782911aa601b202ec05d16753efe0f481469b4b1abc69648fd8dde0f5c205841d052220ac0368da511fa41c45cb8c97119227b62e489ec91fb102c20d840311f93696377840b0836100c148806d11fa354e1eb840b083a106c41583a520e22a6456e8b1916da2e5c4b1896d192e23246558a490b9239747cd865b0cee19e43ed87171ff21a5488348fd972e232447e4d1f8ffe1d9264bc38107ae25a44b1896d129a326c5248e5d0ad22a6458c8ba9009e08543e287810fb6099c13590a512ba257c4a98c2d02ee43841d948fd96da422c59d46ef8816106c148806d11fa216c5b78b990dde0f2464b86090c5e18ac59e8bab01b241c4662c96b1982382a64bc8c3071621cc3c2879117be2eac10a84b711bb1c8c89b91188ddf216c461841b16de102c5cc838b0806237424681c901b21bbc304862b1756365448e8cb31c151bbe06c8381071621cc3c88bab042a186c6ca86ef0685255e656911891fb0a4403688fd12ae2fc41e486090816107420d841f080622f454c8a9b16362b7458c8b6d172e330c34385c7042a27b459d862d0c4607a41c48f7d17522ee4644849106ce0d9425b86950652038c2f789d513fa33cc4ef9119041a42d45ee49ed8c1241c406c896312d6330449e85dd0e4636d425b8bdd109a1e1c5d449bd8d5e22124abcbf10816100c45e8a9b16362e5c43f870b091e0cbc76b48fd8816106c201829100da2a6c58d8bf1172e22f447e83c919861a1c2e387170e421a5424081e910a62cec3ef8d5320e123f645e8b6d16362a6c8458b3b0702036447e8ed7042a0cbc1a1848f12c61c3c49e8db510a501760f4838909220b541ff8199032a1c840a385c900b923f645e887e91bb2dbc5cc8b3d1192422a416c32f10a50a4e35c8da485230a4c035829083ef07dc15e829c8a031fac2658e7685231f3c5a9406b852601b403590be84bb331451f420da062301a035c7cf04ba2b6454a8b15052201ac3178b3907020832035cb15152a2b6434a83d7041a0df41c08b951672231c0f4871b13da196c2ff8e5d176e28fc35a86b30d5601aa106c3d70a02291451f8967193632ac640834120420ebc1d888871a3a083406a81ab05d2242c04b88db12b64232280c3d71cba19dc33c90d5185a2b0c4b18c9b19560ebc1d888871a3a06ac1748c068933260c52890c885232c5454a8ad904ba0f5c370841f083a))) (q (q (ReplayFast.packedGroup 6 0xd42106c07b00f201f48da84011fc62a8c00a8019002e083452186c322d229ac90391ef1d55462e40d918aa3df01f453d8a7300f6006400b8015080610144f583bf23de2282903c623006a00cc0f08103027d3aae539807d14f60dc400a8017003246d451c83df22d229ac1068a430c463aac7f18aa30d86481c071812d1c1a196c38d88ad1469481e1ef8623006a00cc00c8017002a04fc6a681c913ce118c3338995240b29046de4fe380fa29ec00a8017003246d451c83df22d229ac1068a430c4629cc1b88a6514ba00d4019841124060d54071813f0392118c4cb899312ce32ac1a088871a3a47340608fe2a4070f7c5328a5d005225c44b98a4119e6265c5288dbd067e47e42318889110e3474164856902fa0b8c0d28c2ea403188c30051ff928608da8fec2af0f7d3e9e2ce85fe95770c0c228420da3d2216c1064a1b855e11041e3420da3d2083455188ad00fa01ec03c8019002e005451c8401143601f453d8a7300f2006400b8015080610144f5889b07821af47d34a1b80fa29ec1ef91e9041a2a8c4568019002e00548b48a6b0bc618bc8f3839913f229cc1b8803500661fec23181c9027e038c67c8e0d0cb61c6a3fdc3df132e0c264b38aba841b0c2400c8017002a45a453591e90bc618bc8f3839913f229cc03e8a7b06e201ec03c8411236a28e420091fb1a3a3b8c10687fb06a508365328a5d07be00a44b88cf3041a277a3fdc019002e00548b48a6b0bc6479c1cc89f914e608b41128a6514ba01f453d841123f6347477180971436301c44383df06e200d4019802906aa47b4078813f11ae072423189970e621f3c3fd51fb87be10441b88a5114ae096e4b3897311de0cfc1a9825b23f1447e33386ab223e36f2184c019002e00548b48a6b23d2178c31791e7073227e4539807d14f60dc4206830904520d4c4b98997238247e61ef8460a3ef0f7c8e051f586e2103c0798354a0ef0f7483b51f38d8e22c444b44cb8d66132c2f551f1839204fa6e5c371080a372a8f7c2fd0156205c15a51ed94e6178c03e8a7b06e2006400b801501c604540dd8355038210148f5c3c113d547a600c8017002a28d28bfc03900661e548bf51e7806a00cc00a8143028e06d408a5169802a005c00c91691469479620083c0a3c71cac4d0516994e601f453d83710032005c00a916923c32a2c8efc85b147247761ef80d90cde471e1a08967237b29146de45038c1e0364867834112c625ac6aa89230a05273e06c860f139e36e28b4ca7322d22a0c076807d14f60dc400c8017002a216c51c83df01b2183c8d58dfb06821a544b1896b1842330449183551b720494208865b03922a8c456871aa2d3045c00c8017002a18848de865b10b628e4333916913cd46f603e8a7b002a005c00c885b14720f7c539837101b20d044b58cc10032005c00a8ea1145e1f3c54b90db8f22471a750c61b1d4101f600c8017002a2a6c03e91c0959f183c6dc86ab1c091bae06c86ea80fb2a6c03e860921b62a0c305860f159d436e00c8015002e436c51791d51456186454591bd238e453a8dec019002e0054887c791229d436e30486170c362b3e54591bd14d506c6093896f06ad01f600b801500322a6c5678aa314e611545328a5d005201f44fd8a03140a27f46558cc113ee25b486d89f906e608541a1833f01b603641f28a6b23aa29fc25b91db151619bc79d8ed30362290c210910ea1b7006400b8015072a477203ec017002a006454d8a7300fa29ac1cb91d514fe436c53791dda3b2453a8edc62f2379436e5328a5d00520dcc10a878118f23284394872701b6035486d51d5872e006400b80150c62453c873c8c521cd01f65398017002a006403e8a9b06ea03648ed8a8f23ba27e46508a2f0f161f3c3e28a9714621ffc8ea87b89943085465051dd8032005c00a83950f1a45dc8a751db8f9e2a5c8eb8a6f072a47663c99176a3af1c8c06c8375042a33f41a151d5855e1ffc8e9c24f0ec94746127876ca39f1fcc48351cd88460d540d78888a397030c0a951c9877e0be415a40e9884603a41aa51c7807200cc2e4861f0a5d471634d88890c82100c4c4c14907810fa61f488e3131134d645f8d3480fb006400b801500fa28d28e1c4c7181101f600a8017003201f48e0c85b147146fe3918e08a37b0e5c7df51ab8032005c00a86210c5e18ac5418a2b14fe469625b90ce80fb29dc5678a7300fa006400b8015146a46941eb8aa30836006400b8015235618843178a83145646ee07680d9214946ae46391a51546106c00c8017002a46ac1ca89f900d6006400b8015072a27e41cb8a2b234a219c561896318420d541a980e301da088c1168a43151e180463b87650d8a202c05551ab87ae4536439914d0032005c00a914e9f7f00d40198fbea34b00d4019836f06ea29ac54d919d8c5e3efa03ecacf154629dc53980150032005c20d8a8b2246279c1eb88751f82106c03c807d147e32ac64d8f7907621a540a486930ca52b3e00c8017002a46748d591b514724694201842f086e10e405586d10d8e279c5678015002e006451c8a770d2a299452e80291f2e2a4c1eb87252373267c80b51a5802a005c00c919d234a22628dbc97906ad46d600c8017002a46ce42d8a349ce703b47398e06a35746748d551b188e61c6a8d7cdbf143124e63518938a35b03cc2f751ab802e) (ReplayFast.packedGroup 6 0xd40198447006e0d8c09e9177028500de03d8033006e0a0c1448793242d48c63b9872300fa0d9c1b280e3020a088c5419227899e34ba911cd0d13aa0dbc54d807d086a22bc1b380e3241204149138a82a41301f41b7843506ca0d9c4578017002a006403c8a2b070229bc120915104ee12440da811103da02ac36a8f7b0b3a22728c5c017231648226ffc66f0bb134361b78a9b00fa01e401a8033006e37fc6868a7b06fa0dfc5378a6b24460a24917c363027a050c0db91778c5e07ba686cdff002e005400c8a9b00fa01e42148431086629dc0b480ab10b628e472e87c50cb619bc3338a31151634344f34dff802e005400c8a9b22ee27e41be8381147a29ac8e091db151632cc8ea866f1bfe29fa8bbc07d15360dbc1b283670032005c00a92230482488400b801500320dbc03e917714f60dfc535885b020228e40558dbd0f8a199c51889e7245b153440187b6a45700e40198019002e005435b85f1151613142678a2f0c5614aa8a8c36f00fa0d9c07191511506489c8f8c8ab23e1454603e836f06ca09041b38017002a0064082810d145602ac1bf86d522a228f2914c36f00fa0d9c0718017002a00641be8381147a29ac8ed810515162a0c35b8aa3115e489e7a285eea44b19bc6de52238032005400b87932443009c3e791c0a28b01f4019803710871e344214a9380fa451403c8019002e00542018435085210c455181690156222449488870d36290c4f3810519f60da454982450fde286290fc64f243b167c3db521b902e1b4445041a583460694444521986c6181a90bc2f5066d485645088391135484e1c481051ac5484608286231a99483e21f88a0a30322cc8c0520d85fe0942905c1d701b20492904c30104a147c6457916ca3d729044ca51c384a20db28d7c07d06ca0db408283a2a2d322cc21a88989bc30bac6f0514183ea0cfa6f0c2df08c137160608c2494e720d423447fb839237122f3c65b0e2d0d463078e06857b199c43b420d8cce176a03ec07d14f629cc15e8aa30822179c3fd820d14ae23bc6f0420d94e60d44541807d14f60af4551820d1af62a2a3fdc5e7235e0d44541820d15160af455186a100fa29ec539841122d229ac03c8035006625dc4b989a3132e182c2f780e30ff604fa2f3c3511506083454582bd15461a8403e8a7b14e610448b48a6b06e2299452e8035006600a43049141153618c453f91c312e225dc4b98cb319e6268c4fb899714a2060c2f784cb2096479c44580e301e630b409e8c070392179a8e1ca73041a45a4535807d14f6450415e8aa3235e10441b88079006a00cc1aa80e3027a07240f781b32386295c47791eaa38701f41068079228200d48b48a6b006629cc1a88a8314f60dc415e8aa308220d54071813d03de06cc0e480f106a647d45458a9b0c6229fc30491af0d42299452e8019002e00a400a88eb111627ac79e83c123d60f244cb89671aea0cfc26585eb03ea470a3fdc1c90ff607ba8d7d1f1036e45a45358033006a07048d751f180fa08341a8916914d601e401a8033002a07bc08a91af827e04f48a0c86923d10af61a8820d22d229ac03e80350066006400b8015057a27ac8f49141235e110c08a91f0a4070c548f6c5af106d46be03e820d002a006400b82bd13d647a48a0916914d600d401991f1235e005400c8017057a27ac1a8807d19f206ec906889aa35f47b44bb89a300fa083400a8019002e0af44f591e922820d44541916914d600d40198115027e04f4304863110de29fc44c889b23161a548d751ed80fa083400a8019002e0af44f591e9228245a45358035006647b48f8c13f10d204f28f6d1e9002a0d44541807d00f601e408a8cf9038247b4904889aa28301ec03c81ef036e06cc90591409bc329cc106916914d601f453d837100f200d4019835501c6378409f501f87b6407a8f3c3db067e0b061608460a36b24141ed829e8ed7090c3b54de1839207bc0db87fb836647aa15eca7300fa29ec2028351041a2a2c8b48a6b06e200d40198019002e005415e91e715360e644fc91b5147219bc70687fb01c647c46e542bd841a2a2c00c8017002a2a6c15e89711482378215ed16914d60d44541807d14f608345458a9b0c6229fc539840506e2006400b801506a60d5407891c10c160f2c5328a5d005219bc72e8a45147e29244e58967133e326c47781830bb20cfc0fe83af096a12b415e8c249bc3216c7e08a3886a345a45358019002e00546f0807d22d229ac1068351020601e401a80332405483603d80790032005c00a83c10802228c51a51eb80fa29ec53983710032005c00a84631b960f248f55203827e44fc30043518032005c00a8a3500fa29ec539835115461044106807903de45a45358371006a00cc00c8017002a18a442d813f1472038c9018354a2e71e243b24351a2d229ac03e820d06a2005400c80170d9a279c5458a7314f60dc432e8a9b0c52216c8b98a3907320f7c72889f8a4170f04904c8a30801481e1b89139880a44e28f7c2af078d3f8e84d805086a346d41a84eab8b0e1d3a1a8c07d041a01e40f7916914d601ec00c8017002a28e420091ef06a237863148a3486a301f4106916914d600d40198019002e00548b9813f01c628d403e8a7b07be0834545916914d629cc00c8017002a0e644fc866f1b7a0dc45228a4912ce25cc477833f1bc2)) (q (ReplayFast.packedGroup 6 0xd401c80330bd61bd426285a30a4e21c42944029800a2a0c00c8015002e01f401a83911456036401b86ad1516476453d81d713f229dc48e812501ce03ac3ba872314122754648821514ca29740149159197a17a4259902f0ea91ab600c8017002a27e48ec8a7b006a00dc03e8a9b072228ac06c80aa861f03ac35685ee83f31dd426784b7218102ae10a87750e4600e40198019002e005442d886914720f7c1a3896918a631e43e78a2f152e01e62e4913c800b00d403e803723b201e41878aa3000a2a2c35c92110032005400b8a2b13f20e8c31086010bfe036407184c514ee2474504812714ce013c54b90db145d00161878aa300fa006400b801513f2476453d8035006e00e401980050fca2a5c54d83911456075c06c8a77123a27c48d58d95145e18943008f43227900160fc807914fe1b2c05591d90032005c00a8035006e01f40028d3b872228d253fc1f900fa006400b801513f21dd401a80371a7602ac1af860709ca29fc54d83910dd628aa69dc07d002e47643a380371a7602a4128836d020a001269dc74723b200dc002807d0032041481986070c4e13d2002c017002a006403e89f90eea29ec3918a2b01b229dc48e8a09235600143a84a77842a324a187c07903f201f400c8017002a1d1c21f86cd2366226c4509175004e006400b801515361f3c4518a3883f301e400c8017002a27e453b80370eea476453d8fbb19e62a6c00c8015002e1c8c1e58e1b145e189403e8035072228ac4ca8969141a18ec5328a5d005234ec55181f9061d34ee03e87230d9a17fc30084c506be3c4c3a740798032005c00a89f900f229dc8ec8a7b13cf1c8c03dccfd1f7501e600a8019002e279c8ec807d00f601e4201843f015610ec551833323d233a45278889110e1a6c3ef87e515162a5c4618d0480f3005403c8747236605ac00c801713ce00d403e8d3b12d6330454d83911456036410691c09a77006400b801513f200d401b807d042a46bc1c88a2b01b234ec1a351afa3b21d1c00b91af04a20be41e351d9806a01f400c8017002a47561c58a34a36701f400b80a5021a470a8c5c10d06d9035e1f380d7068d32fe3598d2c806b00d403e91b323aa2a8c21a836706ca32fc8ec88991136070c8c551d98032005c00a88b3229d32fe03e803523aa2a8c21a8367197e005454d879723e23c9c7849222a3ab46cc00c8017002a47548a7516ba2d609428ead1b3197e00d400c8017002a47648ea8a34a3b346cc65f803500fa006400b8015145647644f58d6301c628d4873862b0c4a2a2c541866f0d6e31246dc51d9a36632fc01a80371536439c315862507ae2a2c541866f139d46ce00c8017002a46cc51c4cbf8032005c00a8cbf146945c60b48652a2d70c047774cbfa45e29fc01a8037197e2a2c00b8015003212dc8ec89f922d6280c66085d90cde47028b5c4b70ede006400b801522d6328401380db01aa1f4c8b84cbf802e005400c8a7f23b628ac25b80d9197e006400a8017096e45ac910522f94fe00d401b8019002e005454d91d913f21e0491a84b7246e2a2c8ed8a2b01b21774659922ea46f00d491a8015002e006442d8a3923b227e433784b70f0200dc8c285d9245f25244d789cd18a648ba91ac015002e00649105233a29e28e28ecc019002e00548ec9220a4631fbc443522f842a006400b80150e8a44643928a8f14621ffc8328765098a088c28382630b460c1c42844af895e1c9c3a240ab80fa10f421d80aaa457088c144522990960a32905c6ab0bdd477e2e0884ca35701f400c8017002a038c082920b145545e60eb8124806b006400a8017006a28d28bbc57f0b69457647980509a1b18b429340358032005c00a91c1006a2a2c00b8015003234348a6c8c3229d343601b8a7b006a2a2c1ef91ab07be453201ac017002a006403e803500661b848bc8aa323be29ac880915d0c6234345418a7f027a12dc080885b147219bc76989cb148a1f3c72e8a9713d622ac8ba9176a3bf005c00a801914f600dc8ef52239ada226a904c07d080610fc0b88a76a2f3005c00a801922f247028aec079006a00cc8ae5179802e005400c8a7b006e19bc6de8a45148e272c6ba89f722f2290c88091dd145545e601a80330d4236e435b86f122f229aa685c0e31a1545de21f8898a2c7105461751518d5622228a2c8a511353a2634b85ee9a1b01f403c812f03de06dc1b34a938032005c00a88bb22c500de6868a45147e35d470e8cab15363a248a2803723b62a4a8a2c36f0032005c00a922324522a8c5379151228a1e5c50c923114fd2a4e1b7807d006e10d45495101a20201f2744c017002a00641b78d0d148a2a6c03e8a3f195638746ba8a2b07020dfc5378a3d228a47649048a19004e3a245514d0d86de01f400c8017002a2a6c6868a09149e45dc551922b14560e041bf8a6f147a45148ec8a19004e3a263f28e88a45745dc5518d0d149e28244ea8a9b06de01f400c8017002a488c201803723b62a2c4948a43220318a48804a9380fa10a453b8a8b152601b201bc36f00fa01e401a803314f60df4537922f006d488e00b801500320dbc03e836706ca038c082822315061adc54591db14f60df45379145143248ac6b28793152d45de68689d5002e005400c836f1536488c53d837d06fe29bc5359145143245dc8a892310f2e28ba8bbc07d00f2) (q (ReplayFast.packedGroup 6 0x1df425b8507098a181c08780cb0ca536564b3891f1396140c585861904b2365268dc3790a062c2c0eb8619082235e452a8a5713ee23bc68d526590b62c7a91acaf30a062c2c58186a10c1648d45758e0724c335d45288d7aa46b140c5858b030c1609645798411015a298c08b8399246a18c457f85af0efa12dc93089c7135a176428680510fa6498e82d88f4a4c3140c58586a1195635544458dbf0bd61f7c58784c50f1a1d8a921c2ed180d37063558dbe8df300840b445038a06370437c523b911206b42f74e578d6a301a37cce5715f61be44638b1a9f270f8c752c67910ed3a3e33b84b50bb1395e58d8e571646140c6e18b1f017a02e403b862f0e321a54039839107322bcc5778e79a3f635e2039c0b9016e01cc0a38145018e037a730c30d1f25395e72b88ad1635395e28186f91b8318bc58d4db98d2a225a57bce850c7d140e58d850316463a3c91d8aeb0c1e370c58f80bd017201dc38e869524862bdc4ea8e0715e6370452289cb1b7137067308dbd15f52bde3078cb31b71140e74780bd017602e42818b1715ee1c7434a8e57247602f405c8e8f15ee1c7434a8503162e370c58f86f915d6183c5288d75163618ac57f8dbf1b822c3a57bc0771635140e58d882b1b862c7c91d8e8f0df22bac30780bd017201dc315871d15fe1a5473c8b0f24c22bec30780bb01722bdc57980ed1c0e0dd44ee850312f20f247528c4e95ef220405d80b91bfa0e2c1488af709214986575860f15fe1a5473c8b0f06fe036492f8af31bfa3284577525f86f203641ef8c3d24a149764a5826a9d1f370c58f8e8f1635496e06c8346a4b303ac35a85eea4af0e1c77650e38b16438a689cd551956344a92aca51110948ee581923b1635494e033820ca477370c58f8e8f247549462088c4ea49f153c32742798eda1d8c13c87a0905f20bc2834a7394e61bd2926c1cd0de1492e1628460a4930db413c8366a48f059c1e25245a24216ca921c09b01320274337866716161af45835241a3d6118a91fc1670cad48f670f88869c0702f405d87c51c0548ee31086f8a473277c4b88c4ea46f02ec05b8223045a2bbc1ca8793051548d605c80b70132488a917c4c520c9488e0a38145018e0452910c52d218614ba729ce53163d48365ad8b871d5a2dfa904c369241a0d9a50ec003143947de2208819114147c61709104a3d3421c8f0c60f1b71476e4d28a54a3b3185474d51d593b618fc32088890b0a06a406182ef180e24444ef498b8f1216961218764884b0f5c1f28425131623ea0bdc6730dda1bc42d2817b185d46ce5b487c316d546be36b91ab8872226a8bfc8a922f720748bac437113145b6579801d0036007c51d514d917e443e1988856a203221c68e81a505c6301a86dcb99170a3b2c5b750b78b92232439050b189c6012a856c73b067d280620d8c1714020d4a853c60b01b63efc67385daa0e72bac00e801f003628aa814c37106a53f1e2d6866d15053efe0ea86710de13e4e1898c2e800b00148144efb800a3bea6a9c0051aa53d0e00290b09e27001483940a1800a0282764c0051d91027e002809e808f001402340a3800a028a024c00500913bd60028f92809700140254ac7800a2b1a76bc0051dad330e0028cc2986700146194085800a02126cac0ad14c634ee06c81d714ba04ac85b88f500a9324e0cc818d0785308e35588849547062c0b44a9b8fbe1db254bc2cf05652a4e0c7848e95171ad420a888a95071a843764a7b897212cc61142138e46084c5378a7a94ff17c42c385ee94f740bc6038263058a30b2537c22b215a1d423fdc5ef0ff60492109c213214d29ae107834281570e1c1b5407d81b2328200cc62b21cd005e0868366802b1e4c4394005800a182400c8017002a01f41b78a9b015629ac54b8a7f145e2a2c7df8a7b06fa29bc8bf879722d902ae055860f150502ae54d836f0c12006400b8015220228ac54b8a7f07020dfc5178a8b14de3bd451e407d8032005c00a8a35000a182403e8019002e005453f8a8b015629bc1c78a97145e45fc3cb802722da2a4c4394a7f80fa006400b80150c32182c5358a4307224402055c0050c12006400b80150156216c51c8a7f10e62a5c8878a2e952f182403e8019002e005430d860d22f629aa53fc019002e00548a640ab800a01f400c8017002a0e441c58a2b14f6186c30780d9145e290c53f80ab143100d67e38c80800b01f400c8017002a00d40028d3b14d52a3e40a918694cb204444c411b914a226201cc7ff0f6d00de0dd811080671e246b04005806a01f400c8017002a00148ea8a3c800b115406c8117006a00dc00c8017002a299412c8215074600144e8896d23ee0d1a002c0d90bba299422a8035022e09641d1886901b200dc5328215000a2a3c22a8035022e09641d18019002a005c25b8a2f0f16324c5108949007200cc29785a302362a5c2e491e0823708540028a8f006e0c543bf883704c61f7c08d4a7f8f1600e401984e90c4a14aa532ca6f0032005c00a807d14ca00d2002c03500fa006400b8015000a29961c78a3494bb0f6c10b834690e3133c356c6970bd517a63678600805313d430340058032005c00a8a35000a2a0c3568a8b0032005c00a89f923b229ec01a803700fa0e4451580d903ae29dc48e89d513e2365451780290bd219bc3508a39154648244518f448bd3) (ReplayFast.packedGroup 6 0x6743698c0b1792197486b529f963a2b8454e8e6d1eb60dcc94f8b56a54f182c3b884cf096e16bc1888dbea54b216c7f552a38606208a950c6d512df13942ff412586e2182c07680d903ae313c4b78124a53f3c9c59e4e3590b62f7c456929f2542225c1818e352536205c4068feaa3773c9c5d547fb81da03643078375189e25c44bb8cb31246268c2ed865b0ff538d645692a1112e1f7c201885b251e2eec21c8447038206dc2218b9921862e141b883cb1c6a46ec59e4c3d987a313a71ac7230c5e1c6c32d92a31756133c3068773096e1d3c71a85d8a5471c8c78c807b16ad4a8642d928f177622b43918b1d153a1a5436381c525360b6c21b844508822e648618b8506e2481c1e5885913be03b407980f112da275459e8fbb067e2d5c1078f2722762eac30685eaa53f216c456889911361b1c364929b101e20647f5529d8f822f9a94dc073003a007c00d8a38a3b301cc34a885b17762f7c391836506da0e3c434886707222d5c02c8b3d1ada1dd48ec8023175613e494cc52b0a5a15c4260528f915a4a3c6945297902e20347c052958f6e3e02949c62916694a4617a828aa51f01cc31086c30c02225c2ff928d838231c2945c8ad112d4a260398447088a352c00e801f00363bd46a9886906d14a1e45592829f4f1b5444d88a110c23e9a942c4ab0a554a0e3e78bb6a503015c146527f80ae0a2a93ec3011e2549ee0868600a4ef49dc300810d02062d945ae927994162c9a93bcb6117622e2c1b3810114162cba93ad25117753c4e0398f12a4a31f143e78bb510022eda8cdc819101e3e02212c3df084920863bc919a80d7096403546eb87021baa094c61502510a464408290903f0de4928468f903e02a4410468b8d1602043474fd99fe23f62212c3e70849017612c805c80d7220403546eb8f021baa53dc02f14f504a61bb8128a277010c89d49c98c1e2722049c8810125097e30c825ea05f010481741f98c1e07e26fdc3751bf542660589098a06f2a3481b430f8c1e0c3a80fc37d203d412e30b904a9fab126c7ea4fe7893e3f9a939c59f1f2d37ae3958deaa2bf1ddc8af498b9016262a938c8110ed946261c39188a1230afc8484fcd85f23f32553c595154d2a5e1028a9693db032c4f6526f97b21f0c5ed526d8f9e2f6a935c073003a006c00f8a18a4d31f3c5b552678f9e2e52932c073003a006c00f8a3c9fd73fac5f34cdf99be48d201bc0cb006d379e3e98de6a46f41a45f2523580e6006c00f801d158d47760e1836ca1872dbc42d8b6ca0b32d541228bdc9a9701cc6a54f13803a3c4a7d6cbf50d6e2eea729c92513a1391e3378cba9c67100c4434e0388360d4a6fec66f1da5375e1ef8dc386e20cfa6adc1cf1bad352634d86610dd933fe21f836499a7013c67f8e2a990f1fa46694b23804605a258dc0d906ea0d0258bc3d1156d2c3e3528d2c961710448144aefa36e2842039cb1b00e62bbc9324073963601cc59188a31156394a581d1eb156d2bfe643852695f708f41b24af38042037a577c07316461f3c7018b1695d719341e042e188c611a4170831894c720044598a1d885e22624ebc7970a5d1ff650e87fc8a07009427940bd886a36a205dc8071ab501ce0398b1a81731f64617409d86ae352413340779c3e222a039c09d24ca01dc0398afb0a062c2c3e7866f162e231405c836f07160e541cb8af315de2bac10a92370eea38ac63e8e90817302ec05c84910926100c05bc3c900eb39344434073817a02ec0398a630fbe2c6c4eb8aef1636298c03a8b0f00ef1f9458b87df017a02ec429885f10a101d60398349163601dc7238b0300ea298c71987df0a062c2c82c8aff009e12dc05b906d0a1216bc2628b17163f1e143b140b7963602dc4d749d79bfa2c3c3f29235162d01de2818b0b00ee2bac3508b1b22b219bc93248b78222482205bca4113ad01de58d8077013b2c3c6e188b680ef2c6c2818b0b0d42178c53180bd016e02743a387e500ee2c5c58f866f11e22bfc31887911d2b44f4861852c9c67140c585860b0692140c58586191c8d379e61688f500a501d63b78075163638cc587877515de0e3c6f38fad043d38ce58d8dfd1c662bbc3c08afe94c7298c58d4e918e461d42531c0730692298a589c2210411298e2818b0b10b6275c58f8a3f195637a47238a0b86fe47724ebc5031616216c9128b1e916f2c7c3e78b170f0a3a4235bc60b0d6d026e20887230eea08b491e87508133275c52840778fca2c5c45b8e9480e7370c579807315de0ddc20885031616115444080bd0176026c04c809d163e1f3c3e28b171626282c4288853119621ac03b87850f222c3c1168a6314a2346c6bd8d79160e2c0c34a864f154e17fa531c9731a55282e3ef87ff110e2c3c52887230eea08b45054073817a02ec0398b1714c61f7c58d92358f2621427d6c0bb016e0a34101828a9b2b0a341458203043d346e34d8d78954f129c27a4a6396362bcc208888700e62c5c3c98af3082229444b98967017602dc1b8902904460a1c145820b073238ac575407380e62c6a056c78f00c901ce91a80ad15d60e643148072815b48d457984110a062c2c55380ad01360264531809d0c32075c1bc8d1b0d2a1a94353869b160e36544cb89f308c6119c161830d180e416c37b83dd1f59365657983790a062c2c30c811700ee02644d88d950b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c86b8b3d01b629ec02b8b57062a0df4135894718f635543aa85eb19221a8c8174e3f984a1964327818d0ae61a4a612c58d0ad6173a486c60b0ee21c8c26784b70b5e141c50389af135a196c338866d13fa32cc32787450bba14c4107821701aa24346124d4387fa1964327818d0aea1a4a539c85b0ee2197453985ff1776182c34b88f122b22eac59e8d43138e27346598d5518a627c474486f10dda038c0e485a31e3214945ab84ab1c75350e8ac8b3d214e182c58e8ae11da6435c2558a7b0a56149402680570b462d5c376831506fa49744f94a738cba1dc439184c514e62dbc6a18bbb0c161a5c74c85eb1aea27cc71f4d438cba180481980e31a8529ce262865d0ee21c8c5708a9d06e2455c5f38a731142100c8bc91b50d2e1a745dd860101c6481c1aa8b8512e225d44b9844119e628344cb929b20ee1d3c8f392a10fd20ea45d58617140d46d6391917908060dc432e8b1d15c22a748da8bbb0c02038c9038355170a25dc22089f72536389c9508baaa36b19743b887230c163a642f587e713aa277465989791da639b62598e6ca2f307043008bbb0c161a5c7044a73898a19743ef859d10321d3c94d8a09141e32cc4d1903f167a29cc34b8bbb2017040c3004a7394e618048058bba94e7038c08185f51775103e42d88ab17da1dc44578b9910c2218c42f8bd50e461a54449888f081e1b5436686d725362f2432e8a7306ce180c86184c51d3a2cf449e89ef1326258c7138bab22ae2f9c8c38b851f76372c5ab81c91e31455e8778e429d3b18648ab4a738cba038c5398d43967a186481f8e53106129ce39190232186481c5c291872539103e34a885b17da1dc45cc8bd51776182c9538bab081e038c0e185ef13aa27644ee8d75196633cc4a6892511de27cc7df8831167a3a746a181c903de06440c383c1170a0f2c5394e9d86e20df45b78b5706ca015c1208fb12535350e74e80cf1eae051c5ab804d1a853a760e18bbb0c162c745708a9d0bb617745358a5d0cba19b42598bc91d3a23ec3688b5711a64a6c05f81151aaf09041b2483181b20dfc8bc440f90b62f545f6869517322c745708a9d06ce103c86141f183de07c40c7805702851f860ca8400881f0dc430587710e4646fc42c893b13be476426b84d512da28344ea8405081a103c2f7890b012e03c463188db12b63a4410787e1236a0cfa092c85b1c6a2f545ef8723163a2b8409288311132226c2cf880f0d2a4aa494d8bbb038606e436981bf0c162f2432e88f11756355c42c89a112da330481f85db1da6435c59e80cf01b629ec318833f06de05028dcc38f078e081c1284d5787920f045c283cb1732277c4d0848d13aa33041cb91e91c0e2cf2418c85b17aa1c8c20188312186355c95991b9173210dc94d8579101a225c34a929ea3734acc2018723163a2b8454e837107962e14220929b101a225c34a86d523b22eea6abc85b0e462f5441890c3080646ec5f391b9112e1f7c181880d2536067421c81c1037a2e641b88d571776180430386290c4a131459e8bab01b21dcc1a08c7d0e9d355e1b88723163a2b8454e860b23b221644d086970d3e25b44bc8cc11792370c83b834106a6194c107821701aa08cc32d8d56a373100c3918695038a46e494d8579253f1b543688bbb1792182c32e8859237e23c44bc84d5253e2eaa8dcc69508062c745708a9d1d8a10dc5c28b9906e247645dd86cd179219748dc51d98c16382442c84d709aa25e473651bb90b61c8c5ea88311ae620040e28f9725363b1421b8b991ae6071440084550892444e17d87b89063100c42d8b1d15c22a742238435088a10fc94d8b99170a20341e588970d2a1b442cb8bc90cba21644cf8985202e0ebc5f3828f0f7d049642d8e3517aa2f7c5f692a5024a2dbc8dd9113106210d421f92b09063216c5ef8e3517aa2fb4952812516de46ec88983c9136e20c444c889b0fbe205c8ec929b04a2070c78e8367170a0e2c95751bb871e46ec44c889b06ca0d9c40b81c324f946ee4db885b10622eec2018447086a10fc94d8b99170a205c44b81710d2a2cf495391baa227216c5ef8e3517aa2fb4952812516de2d5c8898403086a10fc5cc8b8506fa409e7dd8c69204d444e42d8b57042a4a945ef8e3517aa2fb40928b6f136e20c43b8889911361f7c40b91d92536088c0e18e9106ce28241b78cf3067d26de2228dd290634ab4944889910324aa2092c85b0ee21c8c0928bbb222626dc5ab822d06e6085419f8969129a283413188310ea1444e956885b22264aa494d92b38872110c958cb9907962e12889c819222622645c28437255f0f2c5cc49b790b604945dd92ad255e20648898899170a10dc4db8b98a55f216c954929b0872110c5cc89b717094ab636a92ab902e225a954c85b11363e9c36b929aa22711046e9c819113126de1b88723080a05c459e86291e4e2eac30b84b70b5e26dc262860301c6481a4dbc7710e46141c4d689b718f623bc683874e824b1dc4391860b2226226c44b84030fbe0c0c40b929b0872110c5cc8b85024a0f2c59e8aa916ae3c9c5d584cf096e16bc6e9874ea227182c39186951c12135c26a893b0d2a4a9c5d5860b0ee21c8c58e8a9d129a28349548e070bde2cf46318f270ea22d5c1b9821522254aa63058b1d153a27544ee8cb312f24a7c20188990fbe206440b8e912536) (ReplayFast.packedGroup 6 0x6042b48dc4a6b31f0c5db4e938fde3a4c6f150018eca40043b442ad855a00729abc78f09e54d5640e8898a6a7211438d53518f862ed29a7c3ed07d602129a6c3f307e202129a5c533185d4d263e78bbaa68f1f145da534588520d92925c2cb24950b0616382c0a6870ddc1128d2aa32b200c402801a9917322c5e9407380e64652002c07300093bee0398efaa16701cc8594f4380e63d0a00ec0730039006e039801a803f01cc00f4fb380e63eca76cc0731db13b5e0398ed69b4701cc6d14cc380e6330a619c07318650166039805880b701cc02d4c7180e631c2042c07301094d0642d8bed167a2eac5cc8b570c62005299fc073077e0f04154815f01094cf63c3880909ce1d9a99dc0731e26006c00f801d00961d9a708c38d1c214ce616b821ea66f0e3481140d186fe0342888c073003e444275bc0730da21b4c75b5335a03e30b2999c89924fa0db2998cbef08222e52089c5fd02254cbe5b2822d1799491638d871f0ae6173276ec6ed1dba4912996c0730f1614a4292863100b14cae2ff86070c4e043a88ac073003e4452946c07306d21da494687649e9f1f0c5ec4a6f8b32261e32c8ca90c9e24260c68e428b1307147a7445792124462161c373045a1dd439182150e8a27ec5028c7b184204744b68e910eaa0d4c1ab8a6f04c60cfc1a18589035a0b0c22b817f120e261a994c301049d4c9e01180210982020c10f532591164c8e70f8e9080ef1f9403b8d64a6431044445531f8f7a1edc17e82b2a63b01cc00e801b003e27aa98dc2fb05654c665068a530fca37a298bc22d0ef61d5200ac395118a005298ac4cf0c2a457c74b85f2a62716542538550a62300942a582b4a61f01cc2a380850d020564329530d8f1a1d92646c78f19194c2e085836ca61320744504e438376390a983c1c525fd4c160af83c4a6070aa43dc53018d8225ba93fc79524fd4bfe0de8652a5fb232477b52fb86623d9297cc76f109d4bde0f4871ea0bf417c8e5c95311f5190e321863f0356472a97ac80d112d4bce1918852a5e3226c37f848ea5df01cc4168ed6a5db01cc427884d065e171c76b8cc310fd4bae084809ea5d3070406652e78cde1a84478860b14a2293c52a89cb1aea29044fb85d90bb617ac43b8a83097205fc26b87db24893a5674a92e580e609fc02c52e387323d5a970c84d0af716342bd435b88360d6a96fc0fb013d4b76432885f0e2d4b6e1c592d9838607141b352d7859a0cca96ac70510a54b4e1208da8a5a321a414552cf8c4a2a9a966c24d0ec94b2e20d92c993be293c44652a98c4a4aa2963c1c50eca1d8c962c59b1a954b0e16b83bea5833bbc1b252bf9a1229b295ec7ef01354aee655899d1112221431f82ef0b0a36da95cc38b06c94ade2a784f29aff0e5c6bf52b580e61e442e4862b21ce1c5c1cb839500b24ace89e852d09463672958c7910c561492957c56f0aa54aa660a840ea54b182c34b86eca53f0dc46ee5277842a2d0a8bccac3168124361b8837d168122460e084488aab1964327818d02d1103e42d85ff0c0238d442f85551a8638fc2078595154e129c2978891114207046a592891aa60bec17a890d01fe015c77a82090442020c94f8552921b01cc2ff84a70b2a180471a886310be216c486805913da00841428653043e15bc78ac07f0d252246039885b0bfe180471a85551a86217c71f840f154e14bc253859510c622bc07185e3024a22448bc80a5020606ec41180590ca6151c3da865b0d260f1c03f833723d249dc72e8a451e2a499a8f4c7cf17013c564b9896707be0dc478a8dc2a2f3354c40c82fd0aa60204041856f0802194c1df8e43819605a271ac07311364a3444b4555824a29cc2ff84c510b622bc4319179148a155494a859d1c8515565399179148a387430080e30bfe13142f18595094e15542a880810106100494f87df11221ed440c8e35077e354c08191e8a5430de42028294a53f22843dc81c105f6354a8bcc7cf1b7a2e52721c601024a3e048bc8d530206038c721525d974639f63be84b70c2e39f2903c7730ee22e9a8f4c967139629cc93b91e923ef40fc59551e987be38341b88405068203645944d5380e6006c6a951799032228417d87be9c8738740928a73115e45e48dd87230ee21d3c72187df11421edc2019289172638345b451bb979a2e445058b34a2f32f445ca8a0b167138d65e68bd10e461dc43a74a738cde199c5df490d80e6354c77a810f25123e92207c601024a196432781bb019606340b480731f024a5473891f70b3a007c77a412590b62f7c54e8ae1163a38d45ea8125115e22ac42f886117322fb42078a73179245e45d586170b5e24345dd85ff098a2a9c327865b140d45e642d8e35024a22ac5ef840f17aa217c43088af17322fb45398bc91c7e350c292852f22f2165425384f90c02481c32981bb01964a6c02291e90102020c0b48401237547a60dd929b0aa620648f4520790c2180442d88af17322f542b786930aa647a444888190f6a324c94d8b85021a040c1e590c3167a0dc42028f76a3d322843dc81c105f64a6a8bccb9917aa1964327865b1eea06348bc859d0f6e4a728bcd1790c0213840dd80cb253605a402291bb888246d615583bea2f313145ef87710e462eec27c849522f2271c63d8e430e9e3a2c5f351798c1601343b88723163a2b8454e903f0bb6)) (q (ReplayFast.packedGroup 6 0x193c2cf869510be214c199842928165044a0f8acaa72f007c00d9396a223006c888546187fa193aa2bc3fd28723064a2b545f845a0fea32ac18907fa511418182ff08820bd4327865510b61db4a2ec69517e6516e5f2900717b950865b68371172d2b2e52888888cab51249f8885310be503a0c4c3fd2872512458981890caa516c22794211596193c2cf945d10b648da235c47508d621faa2ec8bf1cd611b443f545b87fa50e460c94599596195a32ac3fd28721954a10944b1596193c35d940f0f221e5ca178fea8cab0ff460c8acb0caa515e00f801b1f564a6a565c01f00362b2c260544d899e38220c4c18910b602941fe86570312193ca26944b05ea0c0ca24923710a651563ca88bd28a701b45c1544d814a10dc4498b2390fe0fe40c58b23098106261fe8657289a4fc2064c0c903115146699944f930a2162876d0ed17e15136052944b0f22503aa1ad4352821512e25f84c300462b2aa24c51b0ae2130aa23c57110a5511628784a3097d17de2fb84f2a8831f145ec5423855608229f9c44108860072589d42327e6009426083fd097e0204041851d0a3e193c0e2801d1a960aaca208797162551060e2801d0876110421582ab1a961a5473880212882037c104822104fa1e54a22811502864e2c73acb9717722db473a8b3aa88b1ae432b88cf077221faa21c3b90cad5106738940ea87f0c0c8895423804a13041fe8081284550f685c8bf4a87723244295423a84650e60e281bd0ca1508e0109422a86f111c222801ca86b024c5c294338f8a2dfaa18d42d285f01b48f44189831205a2a16c06d170937965de8be11bca2eb2a15c7c317e150a60a18145031e037aa13c72b0ea150965c08b9517a205c459c532fa65e2d329f9d3f3014e0ff4010802509820204a11c1690cad19563688654a8430ff432b541f93fe50726f6ca5113fe3874a0e8bab17762f9c6f68bdea83b3acca0dc7450f8a506610a8b50a82b1f145f8540d9d665054884d10917c94fce9f98025281a505e3c884bea81b4fcc012876f09820ff425f80830f0e1e54a065415910e504e52889ff0e8950467c28bf4a81b39c432b864f077a1a54368940d1625503e7cd8bf0a81b100c1118bf317ba4c943f78be4a8172b8458e8bdf16ae0b0c5b7540997ea2eec3508bd4a80f2f343508bb2a8072fbc5db86a117a14ffe5f78bdb1d262f8a9facbdb099e2e9a9f9d3f327ea00943b784c107fa12fc04185710a1e1e2c3cb93ff1ce2195c1de8221280550165eb860b1779500e34a82090446216c7c08bf517ce3a4c5ef5401a8022ef2876d0ed17d550066fe8bd6a7ff39c434785a0a7fb2ee43508bd2a7f70cac16c53f3a7ea009425584c107fa12fc040851d0a3e39c401084030c9e195c36586bb07722fdc9f8887510fe037c467847b08ea1154214814712f725ec87093f292f725ec3e08b36a7eb009436893f4a7ef4fdc9fcc60b0c1e2cca9fbcbb10c322cba9fac64f0a7e13029f9c97116da2cec7ad8bb8a7e33e047f553ef97d61f3c5f853ed87e602129f5c15f032a0f129f4c57509514f9e04293e58a8e1eda9f1c1c103760f1a9f0c2ff08a14f7e0dd80cb02294f765ef866717814f6e2678507136a26821ffc08101060ffa9ecc21506fa099a20cc8c925ed105e20b8419180d1fc611587f10ea14f5e36286c1271f00749c753d58ae215d439051578e56455a9e9c32527a310c424853cf86621e2414553cd98660fd4342867f14be10a40b2848b091e0e240f653cb900620146a94d7d8b9235f29e4c81111414f1e0678146a78b042430353c38bfe180427881031aa53f8e0ea81d71fc54f0617c87bea77f2dac9dec7cf16dd3fd60a68ff4a6d713a49b553bb85fe093a9dcc7c516dd4ede1fe8528a76b3ea45b753b381fa0e8a9d8cb7f275f1f0c5c0530b849a0db498585fd1f3d4eb61b1876c8237203c08d53ab888a111c00f53a3871a4e8a9d4d37d0ed94e9e2fe836ca74b166c45053a3888e04041b55173900e45ca9d0d349176d30ae06c8b7318562e629cfc4ef00954e5e8ad8a30a617462c1b6930b26ce4e5c023518b888e462a9cec38d15ce04fa76cc4f11db210ec21e9234a73749f43b4538789e210cc2189386a7331f3c5fa539789de1db29cac38719c94e4e21483c0a723330c43f538ba7162fba9c7c01b003e28ca9c6c59f038a0c0c00e538b8f822fa29c4cd5306d14e1e00e937ca70b20544098d52a70720244058d52a7031b5c08687610c0d4dfe2a7931ea6fb13bc278937b8036012a9bcc19103d5290e00f801b003a290a9bbc24d1e86181a9bacd010762196c85753738f9e2f7a9b8c28b05120b4c19b536f8f8a2e929b6c765049a337a9b5c78f0ecd4da62c784f2a6b34d645da5367903620746a9536595ce18cc0a14fb39f66181a987c6bf261d4d8e402832710a135066a086f287d3451c0768e2b1bf619bc338866d1062085c1f4536185e60cd28e7c7f5239d4d7e1c48d62a6bb1e248a651f988722262880cec5113220346a94dc5908e0b62474c6530c9e057c2a380848e9b10443a6872d1b8905f61ef8997148a29448fc84631b7a0b14880817d11d131a62308c69067d4d6e1c8838f00b13d261f88f48a283229c69450538e42414c38b50198cba12dc80c92a49b8b0f7c1b8888714a2293c52b896712e62904477835306aa36f48f383412282) (ReplayFast.packedGroup 6 0xdb41c68110aa0f2074121876caa032284a80864eaa0b0c942455503864a1242a80c5991d6153de3ca84bea9df2dcc2088b5a88ff3674a7b847ea927078c85b447f88fe53bc4028803292553bea77847ea9ff418c1d754fd87ae0ecaa7dc2ad0f7153e632b8f8700424c7aa7bc3fd106551860ac816328c20212a7ac09b22d94ece1b683652766011aa79ce1f1cf553c65cd8b8b1bd22e3aa76c64f29da195aa77c3fd0f6d518683e809ea8b32ed45e794d512512c8e1b38365008e091c6a9447fa8b20624a078d9d28c212fc28e851b09820ff404086571c8606fca7788bd0d721c8443f8b2303d211fc1b38bf317062db420d94a6a9df3674a3084bf0a3a13041fe865701021e1ca2c8eb30f2a143c34a818929de2fcca788a9915ba2c645c18b5517a62db45ee8bb906e6106c8ec54f19c86180aa77cd9d07fa195c26080811f0e00840df8e430c061b7405491c2a9db06fc06454eb995638daa74c24d06d9539e9a38bbaa9cb2f4c30c8b3aa9c7106c5b65433a86653865c2841b16dd50ce7d4841b2865537e28e851b0e2d53765c28bdf17ce2dbc3f78c16a9b72dfc93b87250e8953665c2840b1731535e3f78e7aa9ab2dfc2058b92a8b30624a078d9d242a046c1fe86d30da25162a69c32910a5534636886d3293d533e00d8168a997367438b54c19e26354c1b654398f0e12fa6e2c8770f8a3b3a44ac8950fca1f8c5ec489597b61fbc5f1435f94aa27dca1c8e27171106261af94c11b8a22540c4857509861e44a4dc85b27e151ae35d85a0897b1e4425e489586be530444a8dc5894a1ef4a1f8c01077a19640e2949a912b48dca6084a506be0624a688c33112a22de15487bc912b53441af818918660fc4342867f0aea130c3ca87870a3e1474a2494c1094612940128895116e10aca09801f0b3e087432c83bd1b8922dea6794d3299611440128023087a07bc06f946b074622daa69c43b17e62f945aa8bdd16da4af45cb54d186be530425294d10cb20ef4613940e9b8b371416c8ebb107a168400f54d1a9820714a07943f1802200c00f54cf8882110c00f86d1101a168244ac1c51129533654793f0a997532c22881c1038a1812a65c43d0bfe1b2ca64c01d1625531e36694c318e2225aa62cbbb16de3d6c59e54c38d9a17faa60cd9d031152fea1f82a9297b1ee43de854d104d52ee0e08d52a973191c3db859f104d52de6f48b76a96b01b498e4da187ae368472e54b39cba2e0aa4cc0230a9e5262a58c681010952be5f28bdd0bb21cac2d554ad947e32ac4438bf2a75f2dfc9d78b8488a7029c229515f97ce2eac5dd8bdf22be2fb223ac303112d11ce23984750e3d52ae10480a0a5ef22d497b54a997762dbc3fd8b3ca94f2ee45b687fb1675526e2cf801e86bf0d7c0c4949b0c8e523c0e28d9d24e6007aa52d1e91709528e00e94a095530f2c5544da19b420ebaa50d29b0036453a75dc3031d75114e054845295532e145b78b9917be2fb45548b56a93f4a6ca4ec01f003a525e00d8faa912b029c0de8eb10cb10d7e0c4857509560ff4a2294491b3a130c011851d0a3e525ca4e865910b61dbc44a81c518660d7c00f844f0b3e48dca09c32f1cd50d7e33f8c330ede0c0c17f82f50eda527c3cd869506060bfc3b68eb305ea0bec201835f0896330c16c820b17e6504c444435f86060bfc0e280a90dba1db417a84030c060d7c141820b281a2fcaa4fc87910a522560e2867f1866196c44a86cd0da2007c6a582fb05ea1db4759887d05b2082c42d8bf71979385e70b8a02a93b06242ba84c3281e1e449f8549b831236741fe802329331964a4bc18d037a05a2a1ccb6b16a647ec5ca4189a87206241fe87bd077a195aa4ac7910f16209a7b7cf6f003550e60c483fd2872523c90f949387fa5162a48c083263d523e18187b6a91b387c918539798ae4e5c327548b8036165c91f548997ce2dbc5ef8ead16ad20861488b7f16b62df45a188211701521e30385ff0c5227b2a33d46717e948365be920d168552164129234a36311d48d8548396fa1f945c05481970a2fd40358b56a8ff2e0c1488bf2a8fb2f445e68bcf16ca517c5a6547b87622e0aa3ccbb727ea17d2a3bcbad0c1a2ef2a3ac7c317d551ce5f98be517522ee45ee9231099e387c6f5547197162e245c8915f172951be1e583b0a8db2f945ee872b1fae48c2a35c13f06be051aa34c06d170d519e5f487c317dd510e0548448a72f3ac425280a296271b2c00f8acb80363bd24bdc4eb0095211e3f78b908223032c088465597ce1fbc5ef446b8a3615c42e5418987fa0624565944310be06241fe8acb0c9e510c44988750caa50e458984030956211c9cb8455085211ac460847b0cae059c7929467003e1b2c9ef8bf712f6050428e8632a8cf12fc764851d1de94e5e3279443112650e446786bb272d211e0c483fd1596193ca2188930d2a1954a1c8b13117e20e442388bd08a2519c00f86570d960ef41dc815f1e4a07bca3484bb0f2a021410e82d8a8d32fdca22876f0c6651a47598bf317ba2f945d48bb90fde3a6aa34c7890eda2b9c1b1813f17522d5459d90f300f9519e1fe84bf0a3a195c0b394659dea3b22a21d44310fd2b2e56593f0a3a31e348e854638036009aa2bc61717612b2e58981890caa503ca2b83a507fa50e4a24840309561dbc3c887930f0a12fc261801f0106))) (q (q (ReplayFast.packedGroup 6 0xefaa1cc47f094a2baca07541785420efa9cbc5910b3e214a828cb931af22da27e4c2a105fa511c0424aeb9066487ca91801e8a1f2f445db957716d6451c59c44bd91563b1223fc47f0a1e216ca0b93f088ff143c23f818915d63f2462b864f0ca623a40b283bb05ae12f442f889a897b15b425e854d08fe4144acc954ca0a3153405090510f713f26287885b1f92062423f945b07fa5342575c50f08fe062442d8aeb272e193a828d49520a12bae7e4818908fe3c1457594d09f93505c2874c39915630e2287c50f08fe0624ad19439271615b47e454d1a47e48caa2dce710c9a5622a1cc50f08fe0624782850f08fe0624ad093978ada4cfa7e4d38b0c9a56241e382a9055e02140ca8a351f92522a9c5c65707761ef27e4c1c30199143e9c594f710ba11fca2d8fc910661a549c594390a1e4e5c0c484ab0ede5344260887f077e3c742ab8bf3117e22f410d94230af21b2c54c8add16322f945aa8b9717ba5654749821504560f741ed91632819534634a83c907de2fcc5f28b552b262f72a2dc47f272e0624acf82a5077e0fc4a07538ba872143c23f93970312566c34a945b2715468611e836504fa082228dc8951109143e9cb847f0312550c0b2850f0a361e548288c19003a203c155823b064e0c1228dc50f08fe550c0b29397287206243cf851b23421b44a68811b00395346aa1815f29a20aac1df94c30802020c26054c3901e22cca6951a183125402287c47f2a86057c0b29397004250e40c4879b0f32147428f850f2986566c34a86d10d7a007415583bf07924fc48d081ef01be53049efd3df027e2db4a938bb8ab37566cacf539788fe4e5c7e495a0ab3f193c329856d02be0212a1cc47f031250e47af8a8f2b3e0ac400e95a582ca0f1aad1c64f0ada1302ad0d23f1469567e23f8a3507fa48faa1cd439246d56762cd859f0ed9566e15283bf07e24fc2accd42304920072acbc2a5041156565f98b5517ba2f94aaa9593842a43cc3f78f5324a909c613883049bff280c66087c51bfd564610a8b56ab1f0284051809f290956369988b6a99132324644558b972210445b3558985620f1aac3cfa9082256163e28b92ab0700741239422a57b2ecc5a48b8b176a4af45b05423a8460072a39cb6d172e1044a3955819ce2028c410c7b72a46209a23fc47f10b62082791c0a91e4555fe3e79402a8bf2f7c5f68b5717322dbc9d8c7e50135422e8458bf4995f09341b24821995e11fc25f87910f2e50c423f84bf0f161e5c3c884c101020ff46ce8caf03124ec4a2f943d1c9e2082abed57d052247a2a2fc38b2afd4ec623f84bf0f161e5c3c8851d098202041fe94491b3a32bc0c48e4f0ede517ca1e93b129b9517ea2f957f86ce390c32b520d948a28fc70e8cab1f52305c906557d970a2f7c5f68b5716de538411687e5182e0dcc6a353b1a1160a449d84e4faa46487c727508b970e2f845f78b591736422c5b8557b87ae41c2a2fc86d0722414a657c47f28be32bc3c584bea8bf216c23f5445969e3eec5c84957842a255c7dd5199974a517c5a34caf831211fc7a384ab0ede130425f94450102020c28e87910f2e530c65788af113622641ff86d32332122c247839703d932be7a38caf2af255ec5ef8b5717761c8c10a9456aaf755bc52289cb1da64a0aabcd04317a1515e3058cbc995f3d1caad95252aee410c3378b5717321c8c10a8caf1f75405680a9457173954aea958bba95532aa45cc557797da19bc5e85525aa4a2f7a7a3c8ad1e8d55d665985d8a57f4afc68055739a02342473d55718fca39ea766c22d1d9955be43b83d71b7a2dca73fcbdf17762fb45ea8e7f175554d61eb9534aadb04046a9556b8d72193aab4c28f19561ee43ef8ee8a11329b48448884a9bb522470f94dcaacf03b48044de597d22f845ac8b71045a1cac6f2893aa9af2f345bd94d7171d53c642484909bff2f9c6ff8bcea9ab2224a7894d4aacb3c4c6a9836aa9e31fbcaac4f899f1253c45bf556383ce390c329556185222e02aafc0cb008d55764da8a28a15342a45c34de5941a3792aadcb850cde2deaaaccb7d08162e42aabc41116e555569fe8bf2aaa7547c44254f19bf22e02a5bd4f11cf652dc5bd521f8a9a487aaa8c2a32a9f0c8416c554d855a52aaaa5c047009202aa90ec54d243942268448b94aa93499498e8a6d271d545e05395170d9e194aaa3d5450d7e545c32955458a9a1aec32754ab8f7249f4a558826aa87194c32b86d11d61550602d839f050554fe5d98e0716690eb61d68c9b135954f65d38b3916d64fd476f553b858a20daa9ccdcd166554de5dc860f16750b9e1d983b105ce0a72a90cb772a5639720aec01b02ba5482a9ac3df16e554ce140813c9ea3062c7a8427784ee1222a98cb5f1b7e2d9aa97c24706d92a4e0ca8a92aa5b3fc4584552b8cde2ec2a94c48b091e0e4c77e54f9972a10145b54f9fa46a3e7c5634e759cea2fca23fd4f908fd031e0638046a9f336741fe94f90c9d549e6fd8b3a88ff11fc91b55258cde2f32a91c7b705fa1ef2a90d50f0109547ea8e87e516d63de45c0551d96fa3de45b354f99b3a13041fe8081010653e27dbc8191f6d546e6e68b3caa3308641045517814a209ca305515814a209aa89c7cf2a2339745c0550f9032543615187b8aa17058c04f5509a536453e00e914ea9835304088c24106ca) (ReplayFast.packedGroup 6 0x3c74acb55b5800a0f02ad9c71d0a421c6aad8c7b9055256bea5888e8ab5b48b461395ab89ea17faad4d43f1e5154062108906a96319f4a5854dd8c461062a24caa70c0d483640291868053007c6a980289bff10ac6ff4f8787ca21da78ac90712ba0c6a6f6c549003d334e0418f1498030dcc1168cd293c320b4042484596222b54548817d17cd11fe16b840088d719640b382a50542012c275851e863f2f746f58be4831309c40c4847f0aea3e1a0c4c27108d6062418f93c9242a48da28fc01f02ca196218fc27108fe15d4261878f0f0e51fc23f831f186609c42ba83fd098622dc3c39236863f09c423f857509861e1c9f74271908a216c23f846b108a062460683fd08fe15d4260846b108a1964342802304e205a4053831f104248da18fc3fd08fe15d4260846b108a1964011868504e205a40d980a50cfe2784261851d0bfe390c61980250cb6062418f8c01184e20f416895550a3d0c7e2558bf7295d09c61fe847f0aea130423588450cb230cca2489e103120fc445b81651bda1e6c34785a1003e0c7c1384ded88fe15d423588450cfe130c28e89e10cb612ac3ca85ff17ee37b273acadd16322f7473a8b549bdb385c44acbdd1c762d52422c46b0312211444a8f471a852256a80847f0aea130c42287971bda130401280230a3a51241fe846b0cb606243b78d430cb21a047218169014e02940d9882104a21c7c43688c728220daca6e8895241a3712a80c47f0aea21146f683fd08d6350c34095010109211623f85750982008c261851d28920ff42358d430cb21a04ad4884502d206cc38f889f91624fba422c18908fe15d4260846b1a862784ad48681010a0ff432c8165116e4fc442288b1113e007aad4c47f0aea13042358d430d020ff432c802309861474a2495a902d2029c0d9871f281e38e441055a988fe15d41fe846b1a861a0404288b7281d569e1ef8b96ab473e2c85455a196922ecc5da8b61045a509aacfc70f091d566e6de8b92ab2b1c8c6425593a85a51a4ab78d09296d2116406889d108a1682979c04b008e181210ed34f05523c1410e832f269e0b627c3c78b098511ae235847f0c8e3e1c97986cd0d96564c3c588212935564e23f954f8aea130a9ffcb5317b62dac11693feaa9b4d3c1e152f388d6216c97986d30da23e1c23f86470aea130490e801eaa0322dc9f852f388d6216c9795419a83232f2979cf8708d611fc2ba92f31e46130c3c594b927e14bce7c3847f0c8e3674a69921daa464fc27c3c46b08fe15d46f6c7910985223e5ba8b4717462d7c7668b88894b2f545bd92bf171d11ae4479237111e11ac0c4847f0c9237b461984a5243a535463583230cfe1a1425186950aea12ac3b784c30a3a1e1c3ca92f31f0e2fca979c8bf1986123c2458fa3025a180a635c3f118d5487623f8ded0cfe223c2ba865b243911ae23f8ded0cfe30cc25286d10da62294235801f101e4bca90ecbf70956130c3c394ae9ceb0b0c5b64deda81e223e252847f0c8e12ac600921d2a461f7ca6994d5111e007a28fd31f00fe38e43ff848f0986037c28e851f0f2a04fc128836d1ce9223e36986950cb62fcc4428a5113962f4c7698bb8894b367423fc47f094a223c42d8ded0c9d536e3e28bcea9ab1b2c367801ea9a71aec35f801ea92b2eac5ab8bd50dd62cf2a38d471172551b63c58ae6a8ab133c9b754398cde2f3a6f6c47f094a2bac6f693f0a7bf0efc178848aa5732e945a88bb5166e4d4c03e4fc9a69e534c0424dff8652123a6f6c47f094a37b44478791004637fa7c3d1c900da29444ff94da9bff130c0408f870cad37b6447885b111e1e44261808308fe129441994390cae057c6f681891bfe4ae4365801f10be3f249ef52b98f261b74054885f292937fe6f6888f0f0a1e4423f84a515d620cca1c94110f260094a248eb3074a1a540c484ab0ede23146ff86cb003e0ca443388530fbe49f41b2940b110a29444ff941a9bff0e9436e80a904a237fc95c940a9bff40547598dff283550e636884bd003d37b6447885b08fe223c6f684a50d7e1e44a258656a6a718343078b2c9bdb11fc35f86bb003e223c46184a50cae057c7e481891e8e548c3c286b90f261e4434a84ab0ede4d4c38284c3010637b49efc401077d37b675988c306524f7c42994770fbe37b444253df91860ca40f488530fbe50444428a511396507ca8d5353918651244328720a0a322143f79050911f11fc252888f0c9d4216506908484ef0e1c13b8da895474d4c38c488f88fe1294011888f2872195c4198aeb154621fc4198657289648dc452945480bb2e0ca36805d16a94726a6a8884a27f133c3068e98911f11fc252865702be50e401180df10661a5425180250312472436886cd0d7a007c08d888f103a45fca83876d227e1e8410e82f905e6093428e851f09764f7ca808084911f046c3cc879b097602141f8831f10fe223c13851c988fe129457591c9246d517615a82f905fa1db28e4c47f2a9a020c252943928922bac41984a3004a0624a2e87892392553c405876d05e621ec429554f87de21eca4a51c990fe20e48e4876caa9b11fc2528aeb098648dc3c3945d88fe1294575945caa872e4c5e78831166d549e1ef8e1aaa030f2416c54f787d6534e150954ea9a32db42088b9684e30a8413882d8a92b007c19993969f930bc47e45447859a)) (q (ReplayFast.packedGroup 6 0x119632785470ca6493c43f8cc30316181cb158e42801b1e545d48695096e196c3418c330cfe2f4c30b962d170600342328d358806102c20d8b971a6a2db2232ce19110d003634a8c330f2a2ea433f8bd30c2e1a9c35282b90cb61c8c25b8b1915ba096441587df11061fe44808097125a256c4b083192c462e5c006960d13050036b168b8305721e8c31d83cb13be0ebc4ca829d001a1192b11c67f18661a0cb114465879651bc23281d502a958b6196825f07e2514ab12c14928dd588ea09922d0b9557ee5ce86a1174156ae05a80b10ded34d666183871a6955ae33f9545249e56aa857d0af281d41f644288891ef21f7c2018b6d20fa0e1c56d962493c322144448a6d1ef21f7c2018b9713c22db2a56d56b154e3cba285c0b5015e2c04267850aa15f42bc02e87950ede2a6456e8b1917ba2ea45f88723096e3aa467489d5149e221444487df080657ec5c18a6d1ef2107c5cb8b6d13c22f4c30b87d90cde39743ed8a45295a272c06d85e093c30e1c19887952b5a2324248848b03ce078c0f4808513c2016c16b85c10506090478955fb88062ea4afd84030c1a2ee4b0f9626abf7589c6df961f177156b62e395faa15f2fc48578f9aa95b23ec7fc89070ff252b2857cbf117ba01743ca8ba90ede56b43ed872322922e0c1eb84b70e4621dc32d8677215e588689b8744a15f2c647528a9911f6254c1eb87a30e461a54107899f130642bc17355ad97e201743ca8ba917ba2c6456e8a990d2a1dbcb038bd32b5a56bab03c4b70d4a1a9c30b87d90cde581cb07ca452c1b272c2ec56078fb63a9447d89070ff257d45048a4f1d220bac44355f5896e55d2ad6c25f00ba1e545d484b7065a0aa4a2983eb172e57d46de8a45139617645d486090c1a56b45dc55f584be196c3378c5717a628d483e92e9107220ec0b2871d036e4232a29c2a9248e0a9c51a52e9a45a4ba400e53cd8c7217fa9bfc02526fd4ba640294fa9ebb39745bd42a784320a9c16c4edd80a2143273ac39303d2124a686cb7d1a022e42675cb751a022e224e1c5471ce122563378a36863f56dc974801a84bf153c916920d0a3d08ae906801c843b057c329405d843a01745ee821d17ca1fbc42e818916aa1e7c3b7825f1d262214115822d14a229545b689ff12ce38744fb831f112a22fc1f7887f18660cbc9e64895898a1f1c5aa8bdd16322b7454c84fb10562e5c6758bd3112a085487987c9138618245fb861917fa2cea4e1c9c30bae0d0a4e1cfbf0dda30b42be89c32c1933ae2e48ceb0d7e1aecb078d0c84bf08745f2885d16aa2f743cf876f0d2a097c45f83ef10fe30cc33f832f2aaa4f3428b8b6d01c63ab41b9822d15dd097e34a8bdd043a2f943f7885d16aa1e7c5cb809b16da08548798ceb17a6555412f851701c6041459d8831123a33cc7154ceb8cfe22f42e4871d10fe1c5c0c8862d0ca605940f5421d8f3e21740c4960719d622fc661887f245a30cc33f8093043933ae3cf885d1eba2d545cb8e7519d62e0a73ac79f10ba3d740c4960710ea13ec41583a51dba514c5e98e7527da071421d922d2221514e35f86bb2c413b7642e879f0312581c1d28f5d10ea13ec41595f517a639d4b1193ec9ceb2d548798215172e2f7458c8a9916da534473a822d013640a425c87f712e225dc67989f70686407c2eb85d51db93d7634a95f52aaa3d740c4960728a622fc661887f00da30cc10ec21d1705514e34a95f52aaa0624ade94532c5757dc1f882a9248e28d4782907d2c460f140b28abaac5328b450456279f3258967578a34ac4710f421d91110a9a200c62ecc5d0f7558869069110ac3f059cadb8cfb078e1b3c157801aac3b39c47828547269d0876b08821cac372914b0cc17d22c7104c8b1561792ce05f26fac071185a27146fa56158fee135c3a74df5980e16cc6fa561393ee5812b08c42b085a44427aec8030b7e13947ae560f88764442b06cc070b66073c37955bd8a9e56f2b05d34f267d582605880b308cd445600d9114ac0f151c2e286830aed581637886ed034a241c4e085630b65580e0368b7aa7db4cfc7a493ecac0334b47fc8888abff27042d955fb831257eaafec22b0ff23a42afdc5470cfa15daafcc04300821d52afbcc3311d157d633f88bd0b9221fcad98717032218b4329864f0366151c66181eaabe7151c2bb4ea587ce3a928b1cf9322c557c682d81d50ded57be46495ed83d235f2af5c3ef10fd57a61ee8462abcf06ccaf2c18703d5578e34a9032a0771fdc81d4d0d9bc637ac11184c506ca0db41d181311a19578608584e10095577e2d78baca9af1afc32951c9a39239eca6b86a117154136826817cabbb039c89d55db81fa011aa5ed16b2bb6091ca5e45178c0e145c30045b5800627142da4f37930629441d78f37110d576e103916aabb30f5c1d745b58a12142c2af85b4abaf088c1b24c7d98fa0d02aeac889110a56343f2958aa9a353445f955d3ab9e2eaaae8c553247d3cc67988dbcab9f19bc5d0548ba916315aae6c6d125e9572e4068852ab9310f421d801cab8f08b47568c5f1a5557161e3830502ca0072ae1d43f038a4442ae0c54f09521edc2ce8820ab7f39c415882090a9a1ee41808826ab7b138425455bb8ca6193c0af8543010956e61b78364ab6f059c62b908d07821964a5881990ade1a4aadac1652b2f4234ada4f1d87d6) (q (ReplayFast.packedGroup 6 0x58ecb1b563d8046154aa1cd43917cd58ee9f685172b9a485440794baac732df45bb8dbf16e90fe6ae68897242a203c43f83f90c9e4c1c6f68552ac6f1b349f695cd242a203caa88028ab875734ae15635901e58ae2228898ab87225c90a880f2b7b111c94d55518d9a07040de95510cb155c62eb87449b8b37143e29438aaa3145ca24554787261242a29cf9901414ff6400889695d7153c5754ceb9756574c67553ed8d9a225a96acbbb2a562e2c6808b76a43f1b4c97f4a39947222544f58d011479460e07f80469fb32e3c6808b7a8a4314840a3451386860a4e3a185dc84fb3f642f7427781aa29ea138c00d17e504460d081da801b00345f587b102222f740068beb0fca1c8c9f6800d17d60a4c289818902222f743f2872304e221743cc879b2b7a09f404083f72a2e09dc34a900284fb2174006827d2c6a330a13ec00d0f320624ade879b1c9e487c2a39517010a07b413b91110656570caa8827d09110a4e1388b3b02222f4c30c818917ba00345f587e50e4621743cc879b0cb61a0c619868501c20a4c661832b28a60a9c5c1918316da4b549f6d3fd20054b56ade92d51469460e06c8375182e29444e5896723054b5608585170c920332149c00d17d62f7442e8b972c5658ba088c85d0cfe2f740068beb0fca1c8c138879b0f320624ab882932b82487caa39111287e4fb45c189df2006293c34a8c170ca604445b6429383120a4c96a4aff95fe2e52b1ac5471c9d09de90f86530a2e3bf44f68d53287e09da149c8c12ae2187c43f934d05254b560c495bd2ae21ae430f95470ca6579496a8718ac6730942e785930f6d3606154924684e300345f582710f61233e17c820704ad09c65ee8723119e09c4006879b0f3221746c09632a8a70fbc619832b2b82514ab19d3fd17ba588e5f593d38fca400a138c00d0f32189c5ee879b10ba233c6c0839300ae0624b1993d3001a1e6c3cc885d119e36045ee81892c6656f43138beb0fca0e4c02b8e4f243e30942a382712a2e28348888a532b5250fc5c190232c4558ceade862717d61f941c980570d0630cc661832b054e514c51a8b8301fe050c0a28f2503be33ec00d85cf2312149c5b684c5182e58c670f8a66ab67038c0a253d387de330c1fb85470cae53b47218142a257059c0514d818726015c33f88c103d218b46c095b322561aec35f922327a6354a467c00d246e144e42e800d0f322f745f58b97119e144cb17c7e50e462e0cb16cfd71cf5144e0c4934d0d06151c4e195f3247e144c2548a34919f00345cb962f119e00345ee8723172e217443f962b2c5958be42e867f17ba1c8c0068799031255c4ae095452a8e4444ad4962d9706267cb134affac4e2e02138c76f0e461f941388afeac5730cc34194bf27d9589e20583cb1e6d588e60b8b6caae3170caf9556b8bfe13841c3947395b62bec91949e9ac3a48ca33dc07113d219eaa06ca5b05054f3616b95a8a6e74dcc5ed538b97da2e64ab88b84a60b187c2ff52d58a2617fa8d0cabb0f6d465633e85c30e2d00360068bf2a15f48347c2507d85520f12656c745195a370a83ac1c520e9417e3918eada1de3ab2818d30502be401617d83c09f470ca440292d498d750fc2484ae3a45a2b8c43f865710664e2ca9183f7299d2b8e2a3939094270fd443f49e1a32a1ee210ec01f206101769a7842b091d00360068be517ba3acc02e86952009017602e8795215e00344f08be517ba3acc10e8fd717061fbc73d9231182e2e5c2018d3516da02041c386531c860d9a10ec76f00ba1e54857800d13c22ea425b8be517ba1fbc58c8a991d660e9410e8bd30c2e2b8c7838e9314a2293c4e58a130f8e1f2432785d90a6219c482f87b295c72ea45e9861713c212dc5f28bdd0fde2c6456e8a991d66555435286a70ca6193c2988aa718d648c4a068a51149e085c70e8a1315c6378c3d9905b05ca301a635c40318d6534445f83ef066254a2635d337279908768578c57001a01743ca876f117a0874329887f02ca0eec1dc83ef07e24d34add85c7146a1c7438b91a103d6188ca3949e197ca2ea45ee865b0d0630cc33f8bd30c2e2b8c2018fa31a6a2e0c4f086490d961b3c63591109f474ff44788bb895c748c4afa8a4e93c31a0c9a68c33065a19fc20189e129a222fca94959693c34cdc84683bf0c72192c23585fe88cb2e8c7838ba4801b42bc02e8795001a2f745d4872308ca2b8c5c1907d1fae2b8c5c18a6d1ef222244f08b9716da100c45f8331070e4b6443f939709221b7481183f71f452b8e0c4962315c6151caf9923f1076589a571d34d267e48b4ae1446580ba1e545d48bdd001a42bcb158b8320fa2b8c5288a4f1aea2604ab58dbf1772194c3278149154e119445f8b97081651baab5cba90c12185c3068bd32ad62ee2571d24f170629b47bc888511122e5c5b687df080622fc198838715f612441b2922d0f72194c51a81b315c541f625b8b1915321e8c43a882b0cb630cc33f88f105722f4c5dc861720fa294452a89cb13ee178482586f102f240e283eca6d20fa2e5ab15d62d2bed588e6198647116d5836a1f8d56ab5b4d3443f48399d162212006d0af0d2a2f74391800d27fa19fc45e95ad249e21fc1e48cc3172e58ac5c1840b133e3cda006cbdd215e1a5402e8795001a493c329864f0a8e2a9c232883928c24ba451a80cb0c0d) (ReplayFast.packedGroup 6 0x55c41a2426991861e4c3b7966929e257ec5a48b61165e12dc30d8268a9e3230c3c8879315ce0e5c0f4862f028a1c7c91181c129e159a63918793154657ec5a48b2f07ae58de1c08e1aabf71c8c3c9876f0c1a12dcafd85ab1b9957ee59295d7842a573e49e89fb18f12a8e1c587910f262b9c0f4862f028a051c55180fd0d02037aae1c2030091507e0ae8de51ae61e4c3c8941f00da525aa73cb892b9e57ec95f549796ee2dd45bd955b1d59507e0ae8de51ae61e4c3c8941f286618a4036955b16e649dc594956f286f1bbc5225433ac6e1802a0fc15d1bca35cc3c987910ede115493ac06d14ea2bd45a18ab916f6556c93b8b7503471c8c30b96072bea31e475489f11412293c4ff86f12bfa222477286eb034642626f2cde510be0572767d4590fde52da6f2d69702ba379493a8793283e50b43e28ecf2c922f3aa0fcde524ea057475987930f221dbca0f8bf517ce2eac5ea86550c2e50cca048e9b177550ce5ab8bf52866417c5b75433a1665252a0fc15d0f2649d46f287c500da2dfa134c04f08360dec13454199f0a1f145da8bcf28723ab635088f09bcb5a5c0ae8de524ea1e4c3c8876f0c765a543708eb31d5a2eec5fa8be7153a2c745d5860d099e195425b96990e9d3fde65996689d5b4dbc25b87c517d22a4456a8b1116a22ed45c987db0c1a133c86c87d9283e0df4b0d4e41896e50726f2d27502ba1e4c3c8876f2d2a3904a7396971d663794a4b936f0716133c759860d1fee575c6974de59d5a50cc6f24e4182ba1e44b4a94e72d2e1dbc0ae87910f2649d4b4a95c328321f7c20186e10c7650dc5f38a9d163a2eac720860d096e5a665048cb30f8e1f24b34c5d92cd21772a1bc15d0f221dbca1b55c3ab86539ab4ac6211a9a58de2ff8aa70f35570e20195c31d5a5a5aae1c4310866527a756c5e31d663794ae19637168e2e947568b5eac6f48f464255c3a7561fbc2678b5125462da2a0cc15d2832539c3108d4d0bfe16543cd549d977a1fbc5da5419ad2e49d40ae8eb30f221dbca0c949797ea2f9c5d5865521de3902a0cc15d08061e443b79419286f4dbc7598c85141a294c4438f84a83305742e08eb30f261e443b793ab0c1a506432d871d08ee50eaa0cc4b70f8a50629d5cba50fde2eb293ac15d1156225c40795cd2c6e226ca4e92752b86111ca1b93ab292d49d63ef8eb30f261e443b792752d2a5a5e5ec87c517bd5a5649d8859141a25e4642888ea93b10e4a4e96609f57006c00f8faa9213225c484889aad23319c888568fa9b62f52b34c1810cf54a8e8779316921329bc951479b8c9e242432c415d87f22fac3d8879b02ba09c440b8819222210e4b4791419152226a3cdc3f90f3648da606d24f2a16194a3cdc15d04e2206440b9111172e2f7439183f90f362e0c6068653260e05240dd924916da267c202898328dd30365cb815d04e2206440b91112d1e45045ee83f917d62ee45c183cb0fa61e8c3ef87230ede18ec32d867f181a2fdc5b69421133e461420290971306265c504946f075e306c06d8f0d1905303640c88172222111c606514182ba0fe43cc8b8304e259a428b81032282043459d8bd316da5186202817082bb0fe45f5815d0f61429606d8276983703c406a90a482bb09c4b48924f1836194c327854728c20574888569393060ec2b48d68f188609c2b47c3f927dd5a3621b843922215a2e7158b2aad1316642a95687972a2dac7668b52ad0b2ed46278b36ad07464433f88a70c9e1664951889aa887029ca214169814e008c2a481690cb1320e230846305ba067c641568196ca40fc593567f9152225ab3ec59d0b3212a4051567b814e02944115679916a360ab3bc8b5235559d6a58930f0c9d29be2ce8a6e9337032c4cd86590ade194ab39ccd326fd4bfe32d92fe82bb53ec0ae80a0ace30c0c21c966f24d5453e44d8303229d59be391893cab7b226c18195bcacdb205c7b4514fa756111c8a7566b902e4fc2b34c3032aa2145c6388a6f1aa5599e0db81c10289599643b91e90f9e0f445ca56638f9e55dab30c43708724a6ab2fc32b091159762a39460acb7007c8a7c01b229d59668f08bbaacaf591444c5647ac8e2f72b2ac4432b6e027aa67c1b3030e533ab28cb9116fa0f441d85215888e111490a563b8ade196290ad5cd112e290c00d926b003a007c3ef8a311c8228ba1fcc27107f24854b1d8eb72c97110408d56438c924232b1dc8a5113611042219642a42b09c41fc92151d6e4834a07521584e2485413883f90882110c8888bf1245a3e6a1fcc2712c9622941fc963b2b9a3adc888843924290fe6138964b07f2485408d8eb687f32e5c138964b114a58dc5dc8bdd0e462c6456e8a99080659145b683f90d2a1af45e98e6d86e247621fcc271114a59145b684032c6e1dbc9fe83f90cb65084736867f17ed39b65ee87231772277c50489d512e22c6456e8a99295e324473653fd914a4ff2b27c439086e590ab25c2712c962fc445996512c9e3adc13888b32ca7203c44c5651ac9609c421c8437222222ccae6564f913a20047cd564d87a2100c4cf8983148a4dd2b25c2712c9622c435e8bf127fa3e6ab25cbd317062fc45cb83d117ba5926391866f229221dab23cecd16d9591622384452c875734888564187a258fe4c090c6ac7710dc08d450b961a142c57e5101887e440499956378d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc48548e0c83f35b646cf942d00da51a4ac981f92ade29d457a8b7715721fdc3fc84fb148e182c35092e72c25367e1cc93f72d75178632d85e116fa2f845e68b912ab2501c0b892928bc3182432d91eb0bc6189431488e517aa367c7ae8b33096e1782472c8e5170a2dccb56ca0b1651239647296ad17e92396ab78a4513962394b6e8a0b155a2cb45748773167e581c95f56dd97122cacb6dc0d91d4147ae304865b23d65aecb6ccbd51eba5b5e3919148ad775b5c5bb8b8716e6525c3508f272d755b5ea738f272dab1c8cb538bbb28122e648ac8b3ca9cf5b34a7396cf977650244788baaa3d7196c8f5806d28d207e45bb8b7b0c625b3ab5dd15916515a8632d815d2daa0dbc1ca838b072e21a494596bb0bfe1314036927716862ca45ad87230eea5a82b51c7230eea5a8ab5dd69b17aa5aec5bd56d588aa21ccb618331251647ae8f586250c5244728f5c60919a6196c415806d14ea2bd45bb8b87170a2ae45bd927716861a84a4b87750fb6068c97386310fb23c1c6f48cbf16522dfc3ef87f923c24f9c659816f13e237d214acb7d17be2f845e68b912ab22cd468691eb05295b4e7c596a72da32cf40b88b98ad9f2ca43509158ad9b5b2c5d654e7a9ce5b2e39196c9896e453aa03cb7d17be2f84a0392bf17213ab65b88b5f1d5a2d82b63cbd7169a2f3c5b2877520bd5b0eb6181990326124ab61c6932d8315cc42b56bf87ae386ab5dcbb116660f5c4e7569b80da49dc65d8b28ad332fd45dd94e1153a2b8458e8b6f16ae5024391837323b15a1e792813c940f133c2d78a06accb2d4c5c08bdb172a336cb43558d82164822a12d58d28494ec69d896b6ab7b0dc48565551986a3a82945c06d16f9453e2d585d8a23b01b45a18b7516f61bac59450db975a3afc5ac41f9a8d201b45bb8b751d5a2dea0aec15d10b607e26f2c31518d1145e06a916483f3145c0fc9372990f0dcc1c08b269553354c00d942890db083c641451783f205746f2886d190e436c3cb85170c4a17fc71a88ad115e5afc5548b84a1b755440ae4c8790da37940fc815d190e1e5c88e8b8517da2d5c5b78373045a4a74b4d8b9919b6436a88ec15d0f2e1dbc3e787232d865a644578df6990f37940ae81f90ede18ec88e8a9d163a2fb45d58bbb190e1b844568df71fed44766f2815d03f21dbc88e87cf176e5aecb3287df251544766f2815d03f21dbc45796c1112d21b66f2815d03f259a4436911d115a225c8a7966b2b79453e7c0966d229d5b163e796c38e462e045a9807b17295ace3ef96b32d831f7c3e796bb8e462edc5d38909a1de5652436c15d1212145c312810b021a17fc27284e11c6a354c979886d088a3e92484c15d121250cc435889b136e4ab42238028a23b1dbcb5d84fb0f2e5b045c28ae1163a2fb45ab8bd5177656445cc87230c163eec1be8315079625a44b18cf318d225345068d55132a1024203826b19222abc88e56c18f2e5afe3e78b8116a655dc5ca821506fa00d2b5dc76f190e4a0c3e796649bcb0574b5d879703f21dbc31d8de50dc25a549f896a923d2421e1eb87cf176e2fbc8438ba69bcb0574b5d879703f21dbc6f288652865423e5d3957717a2423ca8884b70c2e178606c8a4513961782b5ecb85153a2b8458e8bed16ae2fd45dd95912d6a1c8c4ef88591412293c4b695fd2c2a43dc3e88ff911f6223435a8906ad7707e4b5c51778ca6193c5539486a2431f3c5db8bef152a2c545d3860d0e4612dc4ef96a727b6293c3ed85630cf244848bb56b9ad6e1f3ca4056b7aac22fbab5acbed0fca2fd2a8ac0a72a295ace54e8b1d17da2eac7fb8bbaad63231c24556af970a2fd45ea96ad967a2e64b55d4d902e15aa654e8b1d17da2eac5fa8bbb0fca3fdab53d1492add5a96b2c8b3c9bcb379464356a3842a5a8606c8c7ead3f1c8c2d5557d977a273c59f50d1aafa2fd45c390d116b10cd619a849092130574a19886b1211518e00e946286b30d643a75551a86621ac44d8909112e5544956830300515a7625b8bac9fef12dc306959514121f4c3e88ff6a7eb1f3c5db8ba727ea2ce48b08b6a9cff151c33e864e990f2f545dd860b0e462fb458e8ae1153a2eac25b84cf0b5e4a9c73f8a070d3e1a8c4d789ad13fa31ec63c95950592321ab4dc8af1136225c40b9660ad332d4c7118b6aaccb2e9cabb8bd1096e59940338ed2acd322bc6c15617910237969d087cf2aee2e9ca0188f083f307e45ef815d1bca35cc5be87930f22585cb4a806cac2f2df41eb815d0f222e8c25b8be10f262d3c5d9806d2ae22cd455195d7961a2b445468b4f16fa2e44aac944506fa585aab8c381219d507e2ec80671a1907e60ae8de51ae607e43918791175a1e4c5ac876f2bad07e60fc872302ba1e445d587930ede5644ae74aa3954653c20fcc15d0f223794a0f96950f261dbc39181f92ae229d457a8b7716862ae45ba8b7324ee133c30684b70fb60df41ef8cbd21b23d4c33b961aaae31c8c3c987912ae22d1c03d8b88aae31e4c1eb87232ae257ee5a48b8b06fa386aab8c3d70ede421e30684cf0e46277c704899f141256544418f3684d3268c4d041f98e4605743c896950f262b9c1348b7716862dd4267860d19d226bc4ea8a0903f217c498b8b2901c6421c0f4862f028909a6391815d0f225a543c9876f04d22d1c49e89fb147e258c1eb82151cba) (ReplayFast.packedGroup 6 0x4582a0fc15d118621cc31786210c5618241eb85e1283e2a345688b0d17222cd45f095591a19507e391917125fe0dfc5c591a517114bfe3918b2d165e46968778ffca2e30f5c3a5917117162cac8d28b88a2e31c8ca038b3f155a2ba45968b2f081645c2915ce1d0dde35a4719c20b245517864618f471ae631bcae68445088e1782069c63b0172057446188730c56188431786091c662e4459a8b6717662e8c1e8840506f2313c25b897112e6507c659898113be265c33c85dd0f8a59441ec83af0e52034c6414e338e46230c439862f0c4218ac3048e3307ae4bfca198b71164e2d745388af1156a3e2c686543386e20dd459552ff87ae1c8c3a592ff280f03649bfccfd06814bfe59f8b2b155a2ba45968b2f1f1645c60be8e1d1ff938ce7a38c6f101e452422492ff1cb902e605c8e33024936ee1eb8dba9c6738cc8f480b922e238cc1eb937f147e598c43b537f915e226c2018897193634cc0a486590b3259c28b8d171024a02e2949c20b18f145c67198c051c6649b4391866f2d4d423e85a8ecca0df189401481bd0382512432c4e33817231bc4078d731d6622acae6889b024a178421c88e5a29237122f0c01b003e1554b4480810ade45c205cc0b911ca4474abc8e33170a2fd45cc94d90bc25ae2719d11d2d720e3c1cc87cf28492396847815d017255e471988cd10e623945c28bf517325364b5a872302e24f6c3148b3c91cb057405c95791c662334439860920de189431487cf2aee2392837c0b92af25ae40ae906ea23b0e54a184e33817238cc9b9508f81724dca719c0b92862423c5c28bf52d6a1c8c7198b6f1fae305a719c0b927b64a4c59e861917ea44749f88bab1a8638fc719924f0c9e57cca39854d2a2e10c494d4e338cb6334cafa937f149e38cca3953db97ea5024801508f817250c40ae906f252602e48f4866f211e413e3e78b6b167254441eb8375209d4a4e0ae8629209a50ca847c0b90bc650c41a4911d0f9e423a88ec6250c0217fcab5810d09ca138421894a2a0df42e4b0b904d0cde47a49fb93a10f9e1a8459c951121462724522504d8c62015c6a18e3f0a5d17860b883991679032e4cf817c817317840658bd515122b345848b7b17ae2e3c1e8840b0172343459990f50c522d94300837101c63d760be8973253d34361bf904c997f41bc0be40b981962f345eb87230bc22e3c5ea8b7b16122b345448bb113be267c5278a45296e32fc5368f930fb61fe435a80b89973277c4b8881e8197178465c80cb17be2f84a928b912ab234345058a41166a43d43148b6703f30dc466b40cb997217840fc80cb170a2fd45cc94d902e22cf487a862916de0dc466b865313025892706c0e31c19032e65c85e103f23d7430085ff0ca6193c0658e430376129c2ca92f301024ba42a94f5d8cde1824312862911c932e62f08cb92a4a501a65cc5e119722e145fa940917321c8c767cfd714d932e62f081f910563d74337956f147e32ac64d94b71d9e194c37187df029232e4a7e4f5d9736337633796d71b7917860fc85e106de0e541c5839725163d745ea8b7b17ae2d345b2932f1586106c66e4f5d9eba447430089ed0ca54476312911c9ebb5a64337969a8bc307e4462845502ba21cc30492930bc22f545448acd16122dec5e68bd717620f5c39189df133e24f448e89d5141229144e389631eba19e433b8ffd2ba618c4599953901b249648388345169a082c10b8a7b06620a3461680e7009a24cc0ee81229ffb1c8c25b87732b2a3ff49ed45e183f24a4c0ae88c510e618242f08be12a4a4a2c5d98331230a213c52787df1bd14a4e0ae88c510e61894329864f22ee2a9c303810d1c863d442188d530b3216344264d9f86ea47622f0c15d118a21cc30481f90ca6193c2f0952b1b3e18c477e866f15c22c7459e87230ce203644ef893d13aa271c4b18fad1b9a039c53d8e2b1b620e041988b569b3f54acae984cf0cde50248df45e1918a21cc2f08d9f2d3e5a926cfcefd1b3e2ef459f87231fb316ac8f04d9f829223144158d9f14ea2bd45bb86a125ce2224783888508062dfc3ef84911ea20cbc9f34d9f918a01b41eb8e5d066228fc2488c9b08060ec22f0c609118a18c4b6796cd292e052403683d71cba0cc451f8d8919360ec477584031d5a3df4a6041f983f2231432d8d9f0bc22f54b6b8fd89b3f196c5ef8be117225564a0388612376180487a80e31c1a2d9a2f0c1f9118a196c2f0886110c650cc2ff860112de13843cd856f0aa61a4c0cb81931b3e2e145b9956f07be29144b38a0b165243d47ab8b5b24ee370a6cfc06d1eae367c8f5cbf522770a545cd4d9f9b3e3e2cb688f8b2ade3684ab48a3e9b3f1804085810d25d24bca425c3d12c9117860fc88c519a6196c415815d10c2218c6a186e30bc25b52371ca7515ea2ddc5c38b8516e6182c35092e72ade22144948a450ff210544e58d751fca435c89d85ea8bc3231403685e1202a539a2f0c057227a14ac2df884b09f20a34252c025043d0a565058b3e83f35a8432d882b02ba1784439836f03f24a2c1cc829483f30574439836f0cb618ec0fc860101c61e6c2b7869302de367c5ea8acd16122dec5eb8b8f1eba12941eb840b2ae6291451f858b12ce326c3714d9f86de367c5c28b732ade0f7c522896714162ca41cc9277067d367e0368399071e1c8cb698bf51736)) (q (ReplayFast.packedGroup 6 0xcfc83b80d525c652bc33683cb0682035483b833f1f76085c107905b11f6257c46982e109aa1b9c2f552e396322b7453d52cf80f22e0c03c8bd317ba2fc4b6b8fc0a5671c8c4cf407990b601e2941c7e50e463f5c4435063881639ec831946ea4a3180496786069fff4fdc5db8b3928063ffa90ad53f16cd46c631286012bc217fa8d2cb3f02e22e6a8bcd6c7179945c642b8f630b9542ae5b290ab164d448644b889b2b9a203c83747798ef21dec3bb8b528ef32e9c3bc8b469d9b2d947668b4c852b2e6c5fa829517ad438693e828aa1a3549459a8e5d00ce4782843d51b0aca19ea61ec0d906ea30f2827c63125c540864b88f5a9ffb18bc79bc39910e53b562058f369b9b25d44a6826286270f2c30581d701b20dfc0b8830b212e1024203896312d633cc6aa89f7132a3b542348c070626416a2f0d523152e1ef2094d443114102e60c981c680f3057405c807917be1c8c0948f7b0c4213142f088c71b1e21cc59e838b072a03645b78b572b2231fe3ba8c7e8bc337347bd84c50c4218045ef8b8502ba178423996948bc32e645fa8bed2d6a53cc5334473918617242f08872825301e45ef80b90dc2057431d8bbb0252231c2398ffd17561dcc74a96a89ffb231c3918b85256a18ac5f688730ee20dbc1ca893d2d7a2d5c4b1902088e7231c391889708e61f7c66c8baa825301e45ef8723017205740948bf51ffa3f5c9c54ffd97762f7c461871917563a56306872323491c66461862b10e64acc74a4129824a01e605c815d00f204a431086011b9a1c644638d8f10e60dbc1c5839513da194c32d90d08e3301e438c91e89b9b18843008f7b115a38d238cc12901725a5409480b91ef6138427286210c02038c03c815d1ffa22b482790f51b9a042c08692f329462c8c12382f505f65ae414595190a2a52c438c95e50ca5413e3e78bef152a2b6458a8b9516d653e47aec3711eb93ff609480b90c42180403c815d10e64a3c6e696b91e4e27b4329865b209d04a603c91e900f204a49364d8f918e18bc1cb887295ff0f5c1ba90ce825302e409488c700f2057457f838b10e618acb3492071b1d2bfe39180b90252231c03c815d15fe3ff4439839727e93ff6391862f27e92bfe39180b90252231c03c815d0c5621cc1b7839510b21f3c4b68ac316a511ce463862b10e60e5c1ca80591e8e368cb3b8437236211cc29585bd003e3672094c07923d201e4936812900f202e49038aff115a363e84393f095ff01e405c86e1224202e4370863b2d66225a094c07924da02e431580790e46363c39180b900f22bfc09480b90c5601e40ae887307321f3cb32412980f204a49364f3787a234326efc3791bbd04a605c862b00f21c8c0948d8f9b1e2bfe4568afe9b9b0e3cb5c4aff933e3e043e78aff17dd363e03c815d10e60e3cb62412980f24a0c094836f0e4601e41eb893d12c60d0406c90de825302e4315807902ba21cc45687cf17de2e5459c925f16d5034e26285a30a4901e605c815d1186034c1b7807907164ad41ca83972d2a105c0948b7716862ca45ba935300f9105e5d993531b9904a63918129173a5afc5a441298e46364c9a9893d13be4bfc4fd8963135a275450481290fb2328c8bc850b225232447fe84171b1e2d1a6e6cb4f166a01f45d1407981a602e4461815d00f2188430096950b921786959871f0e2e064c0da81ea80f302e4069815d1b9a0e3c1c8807916ee2d0c594860f00fa438203cc0d31b9a4d6c1c8838f01720f5c2f08bb3169e2cd4307807d2ae22e8c255862b00f117860698dcd07ae0e441c780b906de230c0ae87231e6e178474a917126a6539a79bc0d31b9a0e3c05c862b0c120e441b788c302ba45c46c988c31e8e35cc90a96292571373605c80d306de05746e68b7d16e62d6c3918f370c5e0e649598b432a4e2dd279bcb7716fa05745948f3721c32dd43158e949e6f183c25b84cf1dbe43844ea4dcd81a60dbc6e68b9116ce2ecc2028f37189e2cd41cc95d717c235ccb4b4f3787a225c44b989df1d6635cc79b8be09b9b02e4069815d0e463734a248b8b07a249441cc92b329cf57ec5ce525196c22e2c20283d1158a2c045408b2f24a234345de54498e46230c0ae94490732277c4b88a092566223c3068ffca567230c2e48d7d0e2e04e495954498e460dbc461815d28923a549a994e725fd3a5646185c90e3e1c5c0c981eb014e3a5442b544991863d1c637880f08920f5c0db871b0e3e196c2e489cf26a64bfa6e6c7230172034c461815d0c1218ac31792ff1b9a2a045808ac517162d841e8840524a23434a245251a4a231ba6e6c8c30c1218ac31792ff0e460dbc6e694e7a8923e2c0944dcd86de230c7a3840302531c8c4ef89711412313c7fe8b5e81a702e4461815d10e61824315862f00b6034c5be8b2916ea04a45b9871300fa2d0a094c8c310e618ac5ba84b70c422ddc267862f16522ae457a8a7500b618240948b5b0bc237341bf8b8713961f643ed9293a1b2586a094c773099e1c8c0768edf025234bc4ea8b43044627f4949828880fb0e0403e40d38172057446188730c42034c317862b00b60f5c38994e7169e2cd45d98ba3096e55c2a73c6090e46507c97f5473ac6e2d22a0fc0d907ae24f44e389631b9a1d0c1a2471386620a2c146820326721c4c24940d38172507c0695449975a2ef459f8b71099e) (ReplayFast.packedGroup 6 0xe2c21a95649e3f10dc73fc8ab2ca5376631880570f2e3ec436e81c303723c62622cfd72111281e00d801f003a28ba3eed1e71fc5121607584850fba248e42d8b848fbb03ac24286950fba216c472cb991d9e2fd23eec0eb090a04923a0cb9d079657ea371c2d510a5121624291e9090a3dbc602448590ea20ac2428b7716f6556c37186950da21b4c455931d101e226417a88f116ea1e4442744858d2a12144cf8f6f14a22e3c5368bd68a7b3dbc6228e08890b239436886d31156200444c893d1ede258c5c7821d1f760bd45a683138f26213a13bc4d51c1103ae03c8bdd0e4603aa091c48510ad03ae189827700f22e0c5dc8bdd02ba03ac460867f024648dc73f9390824719fc4608e951752172438e887f0902215a075cbdd17e20f5c9f78bb913be275449d8a0d127a246c4b189c711923a545d495ed0b922ceca9b80d920e243548f08341068a2d5425c865b0cf20dbc105874101d60cc438e80e7051a07240268122862701e45ee872304ee0c4c33f887500f22e0c5cb83cb0dc22ee45ee8b191532057431d87dd17d62fe48348be5140e2fcc8c888a70fbe206440b8ff722222ea40ce8c0d03e6285c59d953701b20c2c1bf896912d633cc84b8a0d124626542b487d30e9e14f433d95dd1bb1285e31681e10e35281eb178bea8fbb19fc1e588bd1d2a24f45d489630b920c2c38b862d16750c4e03c8bdd0e4601e45c18bf1172e0f2c13b8bb917ba057449e893b147e258c506830b1676340418985d30c1218341a0834517520dbc1be820b16aa015c14482230f9e1cfc5f587550b923c7a189c07917e21f3c03c8b83177224f451f8d010ad23e4c4cf8a5104ee2f745f58add16322a643e287db17ca30b41898bf31cf629b43fc86b521b2301a189c8011162593444e427780f22f74391807917ee2e0c0ae831304ed0cf643a8beb15ba2c6454c8fe91ff201c44468a170fde1f72189cbd317722f7458c8a991ede2fc449e89c7062620ac4ef8a0917f21b9c19e474997e655549e946e79f961f4c616905b21c90cf656e8b1913aa293c9408c91180e44b43f48bf30ea2399c1198b6c86272f4c5dc8f6f17e22fac84f88bf17e6555474a90031c121d24921427780f22f4c5c18f6f00f22f745dc8b8306262ea4267863b172e2fdc5e98add16322a645f886e717d64b8c3bb87a3096e39f450389af13fa32cc63c85dd01aa060419e82768dcf18ec03c8b830e5e2e5c5fb8bd327fa1b9a1f4c60b07d140ee3ba903a9a1b0f7c68650198c164062a78c0212b192c4e3678b129fc702c47f152f1888a4bc27f8c7732b2923664088a6511b2225c36b8ff0a9cf204445694b7912e1b1c44c81c51fe350fc91a42138eea084a399cff10e6534ee1bf8d3aa3ab00b48ea427d8c1609f26facff11be90fa61ba83e882f73fc40bd4ff78efa3fda7aec4111eb91c4e4648712863f059c18f54af910252da3a6c0410e993dde1bf8f76940f185c5034a8786e22a1a22bc77508ad436626b90d8946b182c51a54a3a9e2363a78ac0b31e2952661be95c6a7bf10ac9ef530b803e528a7f1c02b1fc54bc640e930aa5df232497752b5916a4bc2853c8c52569103e947840e9f8f19c48534fa38c163f1a383c7071f45514e3ba95fc80fb186c03e47f18e561fc29ced39d028120c630c8830a5534a3c95452a58cba4a924c3c6cd130d4bb646492ec95c722fc57154498c1a36fa9fac81928a54f5e3649676a717526492748718c2221c2958c5c925613d0e1268f42a6230e94ad14a13917e284a8c8c6bd232117de2cd85f6a5ff1b0c9eb52cf81524c42117cc2d11f6301c11788d2a503293c4ea86a3232e17bc5f980f31cce2db2921cbd317723dbc5f88b1915ba2a645f589df13aa27c45048a4f134232446608fcb1fd2427c5f99555125222143fc96050ce23fe284fc8bf2b9a5a348a24fe9917e0ae43e48c3315c62f927b7c66f1887452472e40eb99222c6456e8a990416083c10a821716aa30b447d833111a626e426a8b3b0eaa1d3c2f880eb248526e61c99280921f02c4059846886273fa4967807917ee057431d8a9915ba2c645ee8bd317722e5c3978beb07960c4c59d92e3137228d4391890e946b036c338909693730dbc879942116aa015c4dc8a3501fa0d9c1b48447088a352c7b78817188528d651a924f0a9e1a1461986590f36037c0b4950f299e3c824dccafb047a11149b8492f839e1bc2117c7e9045e1d42487c7a30c762fac1e58bb917ba2c6456e8a9917f209dc06a834112d2258c4b58cf3141a35546608995192241ec3e9853d213d09de1e5827712d2258c4b58cf3141a3554660899519223f2c83d87d311f6241c29ec7e91bc21d4213bc3cb06820cfc10b820f04ee1f441e588fb185a26e446984d5125e265c83d853d141e1d543a78de10d3f1f9c603453d9346243c2f5869f0a7924be26a8d751c3a24bc648853ca5c701e491b4fe980f23fa45c151c988261fe44454fe980f24b3c8e493fd0c761cbe5fb8a9915ba2f745e98bb9172e2fccaaa83cb081629b45288a4f14aa35d44cf898113ee1adc396872f28f63efc88d898f1fd1472603c8b83259e01e45e98079172e01e45fb8bdd17ca1cac4ef8a4f0dce2fcc3f791c88dcf01e497194210dcd4b8e452964522891b9e5ee8be50e562ee44ef89d5127a258c4c983cb16322b7454c882b0682))) (q (q (ReplayFast.packedGroup 6 0x70c0e28f75078e423432b84010102065406688949c1f216c29e882b001a3e3c73693911c1e4834a0fd41f17be50248038be6a83f4d1ca208eb329b619bc350893d200e28fcacd4e0fa536006c9358f131aa6007c00e821d14860db44c889e525ce1a8470753919f1e4c5a736c00d10b63e3c29e882b2722507c9068eb3292e2eec5ea8bdf17322dbc54e8ae1163a50242088e6ca92f3acc49e8a3f28e71f14a1c959aa83f4a6c00d926b003e0074932821d148645b44c889e525ce35ea9c8c85b0a7a003498bd38f241a5042971c1ef032240c27c7c0a502ca194c32c856f1eea334c34983c5032e0c7c44ac8950aa6009415a48958a9e0ac404f453d90b6003425e88ab024a573497186950da6006c935801f003a290c022853d1f1e22544788a070f2218c494c52e3915612f444d8d7327e6110c7d551638c5e488a834d16311113ede41b87d10b613bc64598ef12b9a3adcb4696529de322ccb27889a9d9f0a3414482f304ad312e3238fb718651d26462884c8e5f272c2ed440994124c5a19ece071896377a075c4451cfd0036075812317ba0cf4204872300191c1e402884e801b1af45f9800d17722f7435e8bf30d7e1aec88886952c46277c4ea9449175223241948ef08813048c075833d0d7a2e0c5ee86950e462fcc7678b96867b048c5ee872302462fdc5e98b8317722f74075869508121cbc5f989df134238245278cc10e0e0cf43a48bea867b30dc26b882b1f960cf2383c70717a51cbe5dc86950da23adcb4687071152046c5f582db17ba2b7458c8a991342382466089a309ae17bc3738c0701e62db483489b717c91c1e7b78bf08813048c5e98bb917062e5c0758bdd0c761cbc7b78bf10e0e2fac34a8eb705b62fdc5c183cb17722f7456e8b191532267c4d08e09130633044d184d70bde1b9c6038409034e51ea383ceb7172e2b7458c8a990d2a203c452965716da508420291d8890b50fc08d412381d6121409187070e462df2383c6bb0d7e4b8c42d872317be0f5c936926b1766231c34a8a9306522cd46fd8b67071610c4759870709213bce1ca8ef2a5c7216c35e86bb0d7e1a543918a8d161a49ac5f08b9117be0b6caac92bf111219dc33c8a4f13020f64aec890312b64242868cc8f28911d363a68d2a824703ac24286bd0d761afc34a812316fa2f844ef8a4f21a2490c5d989a119824b8c5498fd3166a2e8c97dc4b721a94b8e5be83d717c224f451f89df149e2c345468ad117b6400c43b8ea50fae22242b487eb1ff143465368b90a16f1e4c79b412381d6121435d86bf0d2a048c5bb931d10b642dc5ba90bf899e183470450b7970a1ccc8f4412390b6048a27ec62b217d048e07584850d7a1aec35f869509fa231c0918bbb17ea26844ef89a3149e51245d5862b1fa62fb4b5a888d29c20e2c439876f0f2e1f4cb5e4fd395261e447e941238d7e1aec35e8695024624f44ef8a3f149e397475287db0cee1f3c56c8a95162a58045f7412389fa2a4c0914fd38c56172400a8d1580b24882549c8c71b1e07a41cb862f213e1e4c5739223028e051407e8d5301be0ca42188a9282470f5c09187930f2234545978b492c6e2e7268ad3531c12507c2678b2c82470f5c0918a43165e1ccc5ce805b0e2651ca091c8c71d2a24f44ef8a3f149e397475287db0cb619dc0918bad15fa29f456096008247231c31585c9216e048c8734713872a1c4c00a44fd89fa2ef47678b8a988b33f418548e597360c2c59f44fd91ca26844ef89a3149e5124aa484fd0e66311485c473391861e442e48d1489fb2e245368bac86270c9c189448581d6121442d872317662f343058b7d0d2a54945ef8fd30e664a2c86884271cba37645228ba3139635d46fe84fd0bd51cce36886d3115e1ccc9354fd397be54945e6860b16fa2a345c88dbd148a109c4e58d750bd615f47e95281918a0e541988f650dba071479a4dd390b6556a399c43711322064759453da4ca08748398a0b253512160758695090a2b445e68a8d17662df4305853d17c2277c4cf89a113e2293c5228cc1186e216ca92873317bd14f636886d324d614f478f8dd32487216c5ef453d96fa1a545c8853d1d9e2f8271bca4f14d914f65e68b7d1ede0492242c0eb090a14f471b8f9390b6529271bce370a7a1a5442d8f931ede2f449e98bd69f275ad49ed4e378a7a1b4436981251ba722bcb2d8f811b3f10dc6e9453d90b61a5429e8b7716f6556c6cf8b871c6e2ca484f94969c6f182c81f9147138e2d6c6558d55071624a468585ee9b3f1b443698f1f263914f642d88c50d2a367c7c9909f202a38dc29e944d1755427e1cb863121cd3e4e1cb86950da21b4c78f801b1aa6007c10e8a43003a011430594291c1218c42678a069b3f216c462869527ee3e4c6cf909f1c6f2ef45d88bbb2a565484213806d147e168c1988793195638dc42a509fa7ee1a5484f8acd16122ccc5ea80d913be0f5c42c893d13aa25b44e385ef068a43548f080e70cf229ea84fd3f7118a1a547b78b1d15c22cf470489df10b224f426789d512da271c5d58fad2a3630dc3c880e714f638ac96d83810dba4bec5ab4ff7a3c22cfa6cfcd9f177a2eec5b095211a123de26cfcd9f16662f545b283d71bf5367e7b78a9d163a2b845fa8b3d29c2367c5b74fe9967e381c5b84f93a7ee1a5436886d31e3e290c83989d322da) (ReplayFast.packedGroup 6 0x575229ecd1910ea026429e805b1d5a492c92a886910ca0ac401095bf1ce21ee4ae1854d104e498e17b828aa4ab36dc04c524ba4663a6cb0f816719f621a443290551d9e296c99c9246a0ab042c791c43b087a3c4c1b44ead90ea52e274dd2332c3e059c67d84f50bfe180c367943f1aa514f668c8875013218a4a5c853d1b6f0ac473887b90a9a2a9c413830328b617fa67bc10519ed14f629e9232962718a487a902308762c4a68cc0991a32216cabc8b9917be2a745fa8b1d15c22fb4a2f8b570ee25ad41be8e6d167a036430c8db717563a5e04c94b91d2e0ac4adf8e710f7208842a693cd104d3a5e312923323622c4c21d961e9cdb43d4082839120461b2cae492089a33026412c8d1910b655e44668b9917be2a745fa8b1d15c22fb459e87712d6a03641bf861903ae36dc5d58d3b1e12265c528838f0fa2575486186a70d4a1044ab48c071eee492cab94db78b5e1f443e995391396259c2894d479a960da2697c04700920da268cc259022e0e6442d88cd17322f7c54e8bf5163a2b845f68f090ee25ad45d59579138712dc30b85af0fa21f4ca9c89cb1362143402892630bb114f607f81670c0633ec27a4099801a14f404c89c3085e565442d8bbb2b264d6262ec491091606440f649c38132216c5dd934701322ec45de853d18ba216c5dd882b17661c8c5628455001a270c5b09255169208543ba87db06e608b44ef89491412293c1318e9128a63cec3fb8f1498bb026442d93a0924b351c44341a5a0aa21da077c5ab207d026629e80ef10b62314415800d013210bc78f95cd113619c4935929b0d2a32d410e866f11e2451c503909f2a7d026642d8db72d2e36dc29e80ef10b600341d280992d1e3acc4928f850cde20ac35088f118ba427c73687ef2bc10266006853d01de36dc0d2885b01322f54a0c8ba0834b10a41c5836706ca427c01b9597078e42347918e588133003429e842907160d9c071836504460d240778db71d66026468c8f850c161adc0d289d519663f2a68cc53d01de0034214838b06ce038c1b282231b6e216c415845517ea2f9c7d6865513aa27646598a0d284e3fc43ba8bab26822d5c84f9659250200dc68c40998c161dbc3c88d2f099e2e945d686a1013136de006853d01de20ac42d87a3138636dc92a84551d2e2b345eb8bd516ca2d349978723042a1dd41b989df129225c45048eac9d2f003429e80ef1056216c3d189c31b6e49541d2860b124a19bc3918e9b0e4619bc30588c510561a844788c5d213e1e4473687df109e0cbc9f3808107da3a5c99f525590b623141988793072a4a04b61922d11d2194c041807f07d60594906885709263c4c2e5927f03d936de5688b0d179a2f84a928b670c1646144b889d513e2293c35b90931bd23cec494834b1e7a36da756d4530fb6098c1a9961508463c5274dcb5916e208543ba837321b632ec84f8b3e9d2f100caf68929005a036457492e69cdb3f5c6f44c5d8cde3ab45608bad15fa29f473649258c16231454e94090e46249484f8bab096e1dcca058e9b06621e4c7b049c38a7a0034214838b06ca0d9cb0580810106270c9f3916b27961e4c94091a8924b2c745b783e9167903bea4d853d001a216c07788af085e226c62e8a1b2a4219c4ac686952b8e007c10e8d53196a19bc00d88f1228e01145039073072e18c4a1440ef8a7a216cabc80ef001a249485c926d0cde49a43e78b1515b22a54736d2e71cd9249642d9579069210a41c58d632c16038c2ab90b9034b19bc30586a10d6e27546ba8cb3148227cc5288ce310ee54b43788de912520694177842481df55e429e800d074a2f7c54e8bf528122c745708bed2d6a4a9c5d58e97277e0fa459e80ef16ae1e5c6ec904c81df03bc92a43e986a227544ee8cf3124a0fa274bcbf508520e2c6b1836501c6088c7d68e971ac957b633786a11112579661a85daabc32cdc8a38b688133026478355dd97ea19545ef8b9917ea2d5c04d8b6eabaf48b400d55d387923932ae3ca1b003a4fcca8b545fa8be2fd2a5cc54f1c9e5704a9194b91a85568e17c8284ab2b12f445595cd0ce2290aac9ca1b2436545c52151ed8eee47b2ac6ca1b2436545c9354cb59e26354c65a916caae70f746165571a11a0ad2ab5d22517e955a6206830d08cd55262d78e61106d084647988fb00a60844135553f967212f445595cd0ce241ca3a6c15f078d1b9e1b8874d019519c636982278886226a077c7710c161a843918e9909aa135c4e58d751c3a1f4c3e886e7186e1adca29822711fe301c07788da83a719c40e986f0aa7327cc5118837061a54ac35386a5180e57c4730552b94a2288c4f986f51116117441b552799661b9a2b0c1d70ac237d229ec85b0a7934ee4e5891f12ce34eaa90cc5d14364a6c9fac4432a2d286e9fa81671435545e0b29589014a1b4cb2a950f8a9e147a9fac819055e4fd466ec54f0f7d3176368921b0a9a205c62e453d8a7a33745ef81252d6a2fd4a0487232005337629e926d0a7a499c66e8c04a9fb19bca79d1491b79525e40c9186a83f162484687e1019946e61b391b906d94e4644287df1f31032e2088371019539b649486a111e2182c86c8723133e10844f996049c1f50145eb866f212e2c8457289cb12ce500444ad0a5067d14f642d853d112a48b4a0f9410912b14f442d800d1c1e1b747918589037e)) (q (ReplayFast.packedGroup 6 0x6c4348d2e9a77215c42682f70665026e5d193ab168e026c5af497b821225ec93c8a0b166a2cb45928b370ef652624bdcb8916561bac5a24561971e2d9473c8b4c834708540d1452b975612dca05410985820264295810917ae158442d897b17ea3ddc89d86cb0d9e47222b0c10917ae0264160852b10b634ec8f5410981320b04295862509f60964084885b12f63ddc34a86cb0d9e47242e7856117be2a7459e8b99163a4d6482851c98c4a0e6402b8aa9064e4b8c93f8f19028e0be407f93eb01bd3dde42d862525ce25bc2ff860107323e3c27080ff1aa63bd4193823b24fd15867599585162649e2084c09905821e4c295862509f6096442d897b1a76173c78186950d961b3c08485612449042697481089e0748344b786011f1e354a69dc85b0c4a0e6402b8d3b241a25bc7c78aa89a77015c36586cf241a2aa24bdc625071e17e44bd8d5712de24860868d528ae33bd40878f028ac349e46bc8a550ae227dc490410990562f7c54e8b3d17322dbc58e8ae10c32104469d8f7713e629441e483db07ba042434a91c911161fdc2b041098c023a5c97981092c3e575c17d92468a570b0442d852b28220264862920d245a1b3c9c7543990ee1f14a1c5363a90e1962898c77318f1248633786ed0de2168c0eb936320e514ae49082c110b60264898852b0c52523675993ff1f522c4cac253ff97322dbc589c41106e2277c66b452b8b9e14ac5c88b3514162f7a295c5cf1386016c160879301322c4c32d94390cde45dc3f78b3d17321a5436586cf110a0dfc2954b13a7fe2c4c5278a41284b1f14acd53ff967a2e645b78bab0caa03642089551110d44c642d8099218a1a5436586cf22614f165c88bdf2a4a4692898d1312762483410e53b18cde4694912d20d24c946966de8a3f195635e4906916ca263483494d50c5a41a4692589cb1314f22af457c8b5d17123cec3b996dd2c0e1f6c4e588891a5a54048624b138e46282c5348ae9155a032c5934921858202641c78d5710b617e48d29697013225ec07182c1071e355c42d85f9234a2c4cb47892114a2293c48f8a41226125ee2fc838f199e181c9288367047a196421e8d4b02ce25ea2fcc38f1aae17e493451a5a45a3e3c0144d3f97562f9c3b98c791a7e378a898d131244a20c459e45f9871e355c2fc4921924244c6ac28b9892432484842ca0b19ef1f1459b49218caa2cf45d58be7110e20c43b98403124242141b24b13871e33dc5895063a0a2562c4444571949e290430c9225167914ae52a89f7149e2904528852b0822418c2b886f0a0c725cc4b3866f167a4a6c81483271c56088c82ac20b050d34662ff86011d2e13949e249c38c2e186459647dd8bfe18045538d188b9f2a245668b09171e2f545b28b33082234322b8c1d71b7a2cf2295d27916dd0d7e296852b0ae2173a160c2c1291a0d7c3ee82c1291a0d7ca0c806d25162d0c9d88b5a8fbb216c84542c1a91a0d7c03c869501320b043128ceb284a46948318a51123e259c4b98e1d2262270c1b787dd1e11270e4e18a67098a180c071905526430d548049556a34b2e1c85491a517ad44c65bd8b8f16660f2c1855063aa3e3b9ca77888a99d73c9c3eec85b11990b0642d943d10b618ec04c835f00f21a54a4682c12af20964aea8a4f148233aca1289c30efa1f72160c8cd04b2045c314839910e655e49f8876f0f460b04a1e49c3a7fe2e423eec9c30fba2dca4e1c9c308164a0a4e1c7e516ea2d6c30b84b70b5e4c84a958a5513621f443e989f713861432825c3cb0c2e265c4f9907b08c2412c7df8e6085830b045b98b91172a1f767c5928285830b04a8e955917b62d9c5d18a5114aa295c1b88617096e16bc4b389b113ee23bc37a850d20961f72160c2c11702403c77342c18fca52e47738a51149e294c52b896712e638744c08e8111de44c416049c39fc61bd2160c40b0fca0f2c83183af1386372c94f8dc31e1a0dc40ea80c50582320a4e1c7e5156a29c44e18b5ea9731f9453a8ab915ea270c5ba548d86be216cb5c885b01320d7c03c86cf0d960e3c985960d27e1509e7899370a83301b45b953ffaab22cd40b88b7c8ef31de45ed8b4f0f062e8a756d3ff291219bc75653c593da4abe32c92af0ca54d6652886191a754b9e300896f13364b9a1afc35f29354d061c78f0899e3075c67845f98d961b3c2fc8f13199d49a636586cf2991355e21d8d56a4ab52346f5524b86e20d52678c6f519e23c1a8ccc1671cda042c21d80cd07820654070505596ba2d944188b269d5b389c8cc8ba29d2708b47494e978bfe18042538d1993da196229ec43b087a4c2a1afc53d1a3221d404c835f0c4a49a49ac92331d2e4d04934860112de4b9c0818d531d3756fcad48db785ae08821afc53d1a3221d404c8db71d5a0d7c919886926820264adf8e9b0442334c8bb4e9b856252f473887b906ca1534181882686bf026468c8db71d5a14f443a95790cde587c0b38cfb10d213d482a90b91d361a5492595d507be0d7a74dc09902ce33ec8bb8607278a49526dbcd1910ea02649ac8db71d354f362ff8aa70c9d4d667568d188a7b346443a88cd013214f43128f271e120e3c75692691dea4b9c9a0c6cb0d9e0074a1f945aa5cf18044b78f8f021d49a6b0f816719f649a4367943f003549a60b38cfb0c02315c7c792559eea56a46a9524b9c9a) (q (ReplayFast.packedGroup 6 0xc14427886510ce4f7c248934f07da0eec0f6854301be050c32b85fd27d111963ef82fd077e0f243bc425f89ea27e412f4221874a14ac0d1801d08560ca415583bf07920fac1108fa1109e1dbc75994112872291451f89ff1956506c25b846493f323140b3801b200a10ac19483ed078e0bf4427886510ce180c24880ff03d91de6a0885fba15e221212fca33145e27e45188a1914761dec74941a38ef2519c28d8a5114aa38744fb947d29123ab48d9400590b6173c1608109013245dc6698221000a00840d1842d0856095410483bd0cb24944553810f0c5217fa0d1c005004a031c1d285cf0582216c295810904be231404c91770cb61154acb815f290e1a4c26284f50b3a163c2ab8579109a1dbc0d194408a9343bc6ed41a3a2f250447d4854903460f9c1f28423084217e63e284eb95222b545888c2e800b216c04c82c122ee334c06381090bf210b42158029056a00141158ded09d64d8a002c167000a491a2fcc0c70b9e0b041d2885b0a56042412f88c5013245dc66995b70b42565c115815f290e1a4c26284eb003e0ca4b60876f10ce4f7c1e485492881068ea08925515222b545888b5103462e922a4ceb3282250e47d48a451c3a1d546f5822d16a1097e42d80c727e108ae02580470c0d031e42d82c10212026412f86250bf2427c06386cb0d9e41442a4822b1de9031e300896f1d2e27b40639597004210b408745f98132097c42d85cf021217e42fd4a2b8a9e548a2fdc6250bfe180427284e1018e0ac49f18e9b261515861108fa0818f4bcc063961f08560c7a12fc85b0b9e0b0408480990ac2097c36586cf20a21524115853fa8ca18a429f45498d9e1b2cb0f842b003514fe4fc8a2f146e1bac515425f813245dc669854904be0094158922d044213d4104948704aa0014802425f813214fc2a3936304be012a2b0c85b021202642fc885b0ac114fe04c853f22ed173e04c810910b60e5416085cf0d961b3c2fd8bff0c4a1e5c873868f261610ac1928afb1cf20aac11d95c49cf315c40b3908d078e087cad14afb80ae26e41458a5b04062bea5ffc39527e2005419887930c52016c145828d1a963c4c17c823b15f74ce41df45fb8132173c36786cb0212216c1ca85fb0c4a439c985842b2c16151c41045fb8132173c36786cb0212216c1ca85f9002a0cc43c990510c52016c145828d1a96587cae145f98d9e1b2c98585fb0856516a2e7c0990212216c1ca82c115f645dc2e785f895f70264084885b072a0b04312879712de439c300904d13da565c216842b2615173e04c810910b60e5416091770b9e15860848561056239c4b0e87b90a9a10ac4134a39819a0fb407049e196de2cf4425c3751c5517ee985842b055e587c61392328bf34fc42e7c8c506621e4cb6145a1814e02940b2809f0a3e0ad42b7954c8ac302646a181092b8248cc2a4d61f02ce10b42158cfb005114fe349815f0cb249442a7804685830424214885b01320e2c6b1810d06ca408c16086cb2aca49f417982f9230e1522160c2c1021210a442d838b0132408c6b1810d0b9e52541b285611d66565c77e822327e22314248848d06520f249a78f13287214fc2dd8a4513fe38742d08ba31b2639022d0c5f90bf616843ef8d910ea117e643985ff0ede2ffa2e7c625236225bc7d2801c8ac3582c2a38e7122d515261e38efd092223149f842c1813204241c58d63021a10a456d83650bf2355c57d8f132a96152427586590c9e057c42d86930ae615d42d08ab30d1e2314198879310ad042604c810900f21a5442d85610b9e18a436782c110963acc51c8dc513c128e651f8cab1f0650424f0d3ff17e9212e4258e7917bd212e4f08a4f1f06212a4f0ca41130255bc32d955b25d22bac98895d914720a3c4f04e7997ea2e145b78e6d8e463f722b0c85b0132042403c86cf0d9639b4a168d4728321584b014d47820a0e446a390229cdb216c04c810900f21b3c3658695071e39b412083651cf20da408282952d5e3c1c6e24e79a87e39b622795649a130c9c120828a99e32dec7668b8e90972e1c5f08b9b17ae212c5fa4a3d97be1c8c89845cf852a5abc2e78f83149e29044bdc66f2add158603696ac82130b0404c810910b633c44bd86950d961b3c98b85612bba45e48318d092109158636786cb0d2a41443d183a510564f1473685610cde46947bb8a3d0e463f5c9c84e6d9732243473c497b99e2216c04c897b0c4a04241608f030bfe57748bc84c51f0a42145228e1d1cda2e445ae8b45172608b469c4e6d9d662c4c7d44cf190b60b044bd8791013218940848e6d00b243148e4869524d210ec8cc91eb09c214b42d1941119e23c1ca3951fd87be5612783ca3f195646ec7838bcf166e282c5c94cf197be2f545cc8be7167a186467851eba5323bd42fe952ea393216c31291b112de3e3cae4958314b64b0c11050c5a41a49a478150af9a1250e2842c66f2849401680283c4a0a3153ca6a880523f93ddeb0f801b08060abc44495d3248d39e65ef8a9d17322d5c58e8b6f281608b425c8d2b12e233cc83b901f207125ee08483a50582026442d8e790a563ddc8bc9411291a18a44bd4f77874a14ac86286950d961b3c7bb90af271d3dde1d2852b2762158273cc85b02120b0404c8e6d292a39e4ac2885b292a4214a6d4e7990b6026486286cb0d9e483493494d5003a) (ReplayFast.packedGroup 6 0x564427bc4b70987183465e42478f221c6204cc85b016e001404c949f087656dcacb821b118613dc47486492bce00dc434871f0e360db42e3864b048e130c254804891d308f46c9885b016e001404c949f08763acc1c88fa524120d94071822311d22f845de9477244e2eb2474c85b11d227a69b789e59b263acc72089fb18f651046b48751099e5272474ceb317be564469f423d800a026410d88c30f26173c32687190ae2170447481672bce00dc38e8ccf0cfa52c411e84c3065a59f442a48e98ca61964a58832d1b111926acb803706cd15c66a98a32816f086c1d2885b000a48b429e85712b5e0aa445b8c27241a1ee41fe84f90fbe4ac4324864d0a5627946ed81650776194c1e284030cb602da326c8c30f263ff2324d22d145e1b8431d8165077659d432984030552196c66e83c50f72417c1e487df00e915c6002920d0132007c6a98f1309f21304519836925620e44749421b90b6001410d857127e1173e1c78d568ae31afc42d86bb261615c41579069078e19243268aea8437216c9f8885b000a086c83485618a7a565cadb815f267e173c23f95bf246514f6041867d11d1086e002885b043614f4aa294bf2961086e00280990436565c79289e9297a0db42b0836493d318ac3cb838f298221cc1b395450e22413c01b421b90b60014370863b081e086c34a86bb0d7e42e49858a3727e215c621d9187055e49f408f836d06ca0e446b6421b90b64fc4002885b13d242bc83495b70e9a15c43838f051f323db493e821aa15f41a4adb874d0ae21c1c1588f9929623db493e951893d3001442d80990e0e1a04a5882a91eda14f44f495b708fe173ca554f6d9eda52c268ad3cb0f751c16463862b1de6363c68a405d8b861c149a7805d2062021226fca5b010a3c74a7b923309be4c2a843d3a11bf641be86f8b3c84ff1e4413f885698bb2aec62e845095d748fc5759580a0d350fca5f845129621afc474505f977a2e6c5b88b3f07be30f266ecbbb153a2fd458e8b9916de2cf466e8f5b0c1e0f741ed89711966421cb524cdd9732104466e44df8b7a137c6f6946aa0a32e2c5ae835116551d3635f83ba8437508c10d874d08fd32168398a43140e49ac8b69115036303b430780d906ea013c11681b0882f3acc82884171c8227ec63d8c852b411fbe3f784168a932f845de8bad099e1522828cba316be2e9482f8b46a09b528c35f8a388e27230c3c987131ffa016a190cf85257a418c3e2832114a13e865dd8bdf17ea2eac32a913e9eef3a6c5289587110d3c1e461884e9e07026c8318e9b14a13bd601b83c69d9b2e445a28b9320be2d72756d47721b53a6e4ff8e4095f70bcc42749e597c22eb45cd8b7116b20f7c1b890e893232bec31787168137026c5c4403b8d2a1aec35f94d300364a6c88a9265003a290c503926b271e1f6c3ba89910076279439188f128923aa433b89d51aea290452890689d2f2eac5ab807d16793a4e839911500fa281a73cc333059a0b541df4ddba22a4994a7a926a9b2352c4add4d19814a02a417e927d078e0efc143815f08fd33765dd8c3d1679317617a885486272aec1894bff977a2dc46fd8b3e96473ff457d94b1065a3d8a57dc71d2bce194a548cc5705560a84add80a0945f499494d8a43271e45b492f9072864335d4517405d864201723cec8c71b1e0e5c0f4862f24460a063ce8281092128ee1ca950494730e5c0f49162946f5754528899f0e4649b2519c38f199e352c1b34a2f97b251245d24a1992c6370a4fcc67d29624d3ca5f89e9a962360478285708ef3315c92789e88e0f315caa288e90ae20074ad482d72b7d173e2a7924f116e52c22b8d2330a9e493c33e84c30f6e2accb3e84f68ac30e4401b4543a97e4fc2207cbdf240e103a232c3710349103eb548bde877704240b295b72b12027a084c0a5014e543a04cc165087a4234a5894d6800b026400286cd00f2454c42d8109044222ac89094c71135097e217889a82131b3442d840f04be21849f6889b088210fc638810920dd097e0538c590886545cb3d4221814e3e3a084c59926c5001604c8109000a01e436586cf044218941dd88c50f22097c00a84648a270ca44274465a51652d4a34806d06522d0c5ad877520be1c1c5bf43bb8c4a216c34a911d26160eeca18879726e650f4a1895792aa64efc5288a4f1396259c70e8a410a262fb42328a6700ae13141af45138cde544a232cb3d0c3203641ba8512877718946a3843106ce0d942fe824105e601641af885f18b9088642d8099000a01e436786cb0212115411082c125163644945942d24ea51a2160c8c5072a005419887930c52213c02d90e084bf23141c58d47018e094e78993888443216c04c800500f21b3c365869502124474985957927e2097c12982210c2e1f3c5d3425f88622b6c1b28b2305f20c0466e4253aaf208843379513147e291c65589f72aa61bb4aef8bee84432f7c5fa8bed29c24a0a0d1c0d90689031e194843118b9001608480990582173c42d80c7000a18940d186cb0d9e4fc4462909f0f2201641108571003a0aac2158329077e0fac2b0884e84431b3c365802302ce006c94c90050bfa28e20d1c099000a189442d80c70582042468c909f27e10016063885b0b9e0b041d2810901322b9c00286950d961b3c0d188c50a560884129825f00465354215832908ca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x88642d810f00520884124c0991a9631c43b2410f8052043c3c2846b18ee0922235c10f10b656dc014878508d6029c054880900ba337c3b184ed0b1e028c11f87490f0a39e476d447fa8122f545dd8b9916de49842f5446b80521e14124c24908d6231442d95b700521e14190840f0502334c2d0801f08e70ca4405884e849300a43c2824908d736acada801c8493216cadb80290f0a0c8420782810492129c28f86591016057c3b2869305e615cc428440f8092012c3b442818c9e194c0b28099094e012a124c85b19a600a43c287690ec6202c93e82b502ca3dd41e1410f8052092442d95b70502103c05384f10bfe181c314810f07160d94432824b1a8659f43b1440f90b60a049f8840f00510a06014885b07060a0220bc4ed181d0a06a4d802910b656dc1dd8321151e1e2c1404313a8122eec5b78dfb1679092601482490626216cadb8d4308d6029c2788f5f0bfe181c20b8629021e21946f8446b8052092442d95b71a860c4c20784171f1e3dd48da9484882f334cac7939f095215bc349945d1925103eadb83bb151e0e6e00f801d04550c4e62b864f0ca60e6c27883130b32521c6f9822a8737315c329885b02be05941cd948515220efc23f9599273e17fc432827e8737194c0af81650c9e315c927854704564cfc23f959884930924014885b07073d7c9f843138152029c6f6864e85572eb45ac807d167d0926014885b2b6e3e3c189878b04923dd419083bf290a09fc15590b08627216c189424990b60922190d5b707762a3c00f801d009608f2189d3f12b6e00a41dd8a8f0503007c10d427f8ed21d8c180882484934fc4adb80290776493c10d878b047a012c123cf99102a007211ed39b1f3d086e2798f9f102a54220a3c7650492081cad2933a82471db47cf82072b4902de5c98383257102663b4927d0ec501e62cc85950ec501763b2859d0ed100a60028029115a1af47a380790882110c092803b2b9a35cc9f98faa807700a442d80050d7a22b444b80791e8e59ac221844127e6007ca504029800a00a409186b900f100a642d800500761ae43108f7b0c0202dc02e88c7005225bc85391951aa610ac0a340298d72180405b93cd154e19f4a58934f08d60efc214842b0fba00a40f4858f0e3d0176002803b0d721884300809900ba1e44239405d8076001435c885b00ba4fc4a5f95ae816f05940e09596813300ec00286b91ef613143108601074a216c9e68aa70cb652c432c846b02ca02643ee80b70c9a34546c9852b1f0a086c1ef8ecc816f19640b293f12342158204cc00500761ae47bd8aa70cb2059431093cd296211ac340865b098a180442d90f503d602644618d150e3e3acc2d185c10052026c21d8d93077e0f2405b821b9b263acc43b8a4513fe38747208ba313221d3a05bcbab17be2fd432a8b57167a013c30d83588133001401d86b91ef62a9c32c816510b6026463887b727e1026642d805d8d7215849f8403b90b6001431d803b118e026405b86950d761afc10d862b1fa64efc985805d0e0a219c9ef83c9269e19f439081e9210d086e42d821b08564c2c521926b140e2a4c9a984cf237d086e1d2885b04361c4c549852b1d26483411e421b918e1b8420793bf26161e749d090df1bf60f241df8a3b055e08f205bc03b000a231c42d80b70c56429c8ca8147085a10ac98585bd0e2e150ca584147a69e565cadb821b077e05940af868f09bd02de01d8099074a216c00280b715ce14ac0a3904d047a48b410d920d085a321211ecd931d66152420b87ef16a2321c95c421b8a7a582a0a3c03b10b600149f889f9028e10b43bc40b78076216c0028713016e10b49f8814793f21c1a05bc0050076216c38983952b2e057c05b934f010a0cacb5840b78a7a4fc204cc005118e10a41c58d6306ca02dc04c86bb0d7e559204cc38b085200144638649013207a43169195269e123205bc2f905e60f1c24881e9006d02661c58429000a231cacb86491e4a363c0f4862f15460a040a3403b800a086c46180990d761afc05b803b0c561e442e488732442317413f839b027213f4b2194b0807702dc00280990d7e1aec34a821b074a216c11e803b1b2614ac98b920d1e0508f605b800501321afc35d821b1186216c326805b145e0c4c3c9885b0bcd02de00280990d76086c46180b70c561e442e4887326b6488205bc00501321aec35f809b0d2a086c42d803b1b26483421d8eb31f423e1442d8d931d663e846c9936f1d36294444280b706de0e443f792b8816f0d9411189e48137173c2b8409984360e9442d8005016e091c04c823d1b2614ac7c2809b1d9a3a6c7bb890d06421f144418844847b0264002821b048e216c05b88c30f26193402d823d108e100c82f88e90cb652c41968f610e3123a632687931186194c0b295e708a24f8438d832725a1211e32687931186216cacb81650bce28bc2e08b228bcf0c9c68c884e847b2eac5dd8e9517bd0266002821b048e02dc75988c3047a364c04c85c111d2100c2f389e90cb6211c75649e98b82230c32792dd0b322132423cd930e32264474d8a451b7a211cacd4991a7562e8a38cd1fd00e9179e42d8e970e3218bc2f348e9800a086c1238099047a02a473c89e906ce216c05b8eb31b26170446189910cb61c64474959693d3230c4338f6291d300dc1c88365044627a238ccbab1776) (ReplayFast.packedGroup 6 0x1a220bc785082d173e23880790cb1168640a85a48ac309141c7853fa51a3bb229ec8150f7d05a632c864f031a05a2207c109081e1b4c28fc4432b6911ce0b284430779103e0848029081e1e1445584bd2b9a105e403933a866b11049aa4147903a02842718762824709343b3411f8a863dd4ae8410f92e6492a084c10902461afc014811f0f0a043c3679281038a059405292db028e1ffcac491d2828f00a4087811f0246029408486bf0d9e05940e2878525024b6c19a847110b61a541de81470b120f1c3ef83c9040e1da4279909f17fe17ec18943bd814a11da19ac785004a093c3b287ff08ed048e0148109023e1e142388123058336ac00e4123821e00a408f8785118a0424238809902461b7427482c109de092428f85610a7d048e2388473003a0ef208fc109081e07140b28029021e06e4052811f0f1a423442f88670669047e084840f0d9e048c42d86bf014e1a5420b811f098a13cc25388330cb61edc3ef853c823f042420786bf0d9e105c80a81c502ca048cac4802910b6070c34a87630fbe168404f811f019a16243da80cf079220cc32d85e70a922ef45eb8bef0b9e2eb22f3cbed17762eac5ea85cf8bb6339c71245a18a9e12a4aa78832882f042420786cf021e07140b281232b1200a442d86bf03861a5420b809f019a1624b0580cf032a0f242a380e110661edc6ec865b1b3a15cc3ef932d098a16842a48bbd280a359a2d0cbbb0a56359a2a4ce4d110914f680a943d0a7a2fb45dd8bab17aa39f46708e248a7b22145288d750f9e062220bc1230a9e04242078029021e071441984e3095215d4b0541238212103c0e281650d9e0294087802908ee02940538825004a048c8aa8146881f00a4a4d885b151e3d7c985410f821200a4087878510b611c420780251b56007435f8165038a1624ac4841688ff14ac23f44179eea150c6f7440f80520424087878508e2216c2a487ff20ca4c0c9f3815f082e14f4757840e8b3b2e642088b6e8ae317ac5b044178492105c99d4549805204240878549014a05940e284768a931e1423882490a92103c00d8561848e047a2a4c78508e2008c00f854910160ad478344718b36167c3b1410f90b6043a0c4c5eb176d043e0848189021e05940e2958927e1043e014810f0312533400e41898052043c084847127e22a3c98581650a7a027c2a787b703121d6c55945498dba4e7c04c447188e2043c084802927e2152436e80990492587c9cf4549a7e211c4014810902ca071429e840f0a9e20cc7ba83c08a7b070c0e2941e8a3f1b749be809888ef55c41e344718052043c08486bf013209241de93f1082f205415787bf023e153c02543bd8d7e534c17bc01b081d0ad617b82f30ec9091e17c82fd0ec9043e42d8029021e0ef49f8410f805204242cd859f0ec63d7c36586bb0152029c0c484171d92522c6698f75056a491a084c10f005204241238785118620248ef446b827201621c1cb3916a601f45d3432189e23dea18fcd8f118e18ac2968ef300b1091e42d802907060422110cff717790426087802902121e141238221004a36ac00e828182ca4aba110c029021e042412388c30f0a086c20782811b2219f4110934f065e0c8400f842d1b163be2110c10f005204243c282470436103c6c8831f0642147c75884a725620882190c785014a0a8412483be84430c7c01481090f0a043c123821b0502196c115885b0c761d8c04c87690fbe202c0b286e10782100c21e824f0c9a088482f8075110e0f7c52889cb2db90c7e01481090f0a043c123821b0502196c2078d910456216c46186e10c760f2416a884f0fbe202c00f851f02ca129cacb8769080610f4127864d19ba01d482f42478ffe56c2091c025004202942168825024508ae9cf8f7a82130424a4d422197ea2dbc5cc841119b904260878029021208843c5885b0456217c4329245036e091a115c3bb048d088608482b1021e216c01495af0642100c124843d085a059432983c50cb60f243dc82d70fbe082411f8470821300a4110878b021e216c29e85cd021208ac547801a845708ac40a930a84573abc5634109ab5e01fc42d80a502121d3404f831f036e038442f862f0e3d0886087885b005256bc03f822b014a04243a6809f063e070421680e1044218a46a642218052043c42d95af00fe088415480a502121d3404f9307063e100c0e081b71b02196c06780e107921ee43ef846b0ed213cc78c847188e22fb48618b57173256441b88de488d7093c78c846b08e301d485c446b9776430c5cc8bab06e2183484b4221844208ae1248320844310f43a6421b82ce08ac62b410f8052086c3c2810f08d600840128dab0442029c4048c7700ba337c3b1823f0496081c9b48ae708a20454462885508ee11c42368873078a5a1c31a454381023dca295cbd50c162eea26fcb8f20522d92235c02904361e14110880900f21d8c32c84ed2255088610d885b021e00a43c28220877b1534235421b90b6086c1de93f088d7204c63a43bd9ebe00a2115d63b1cc9086e087821b045610b4215801c8457216c9f8821b10b600a47c78246844309242168f8e8437043c0148221085a10ac124821b2909088642d822127e2086e014878b10b6043c115816502ce0ef4613821a845700a43c5885b021e1964329856f0a9e1a4ca1f8197063e027c10dc22b0435)) (q (ReplayFast.packedGroup 6 0x10fc8a288228f63274c08c80b7001a1ec45f589e9914a19c4b4849e584663a424e9c0b7199248da4d6c043007e17c4562496f920e234c0788a7e91272dfc2028b688f3b3f8c286405d847e017238cc8790c9d1b4e5f5877f16a90b665f581358efa2ea2099c4b71751046605b811900524c24a1f81190052207405b88d518de4fc208cc0b70da6046421b8ef11142206487641198da602dc3ce8445172e1b4c5e98bf10cde02dc16c879d08822e0c6808a4911de28fc64d8a4512e60f445dc840316da0ec49508149167650fc32c844117060bfc1818b97014a02a49578c0f023232a42ff815d2c8e04cc09a871916a91e7644d88a1101e23423adc17116751b4e16c8bb90da602dc1e69236873b008c1ce4741898a39f2369c819287e3bfa368ca4113021b361e893748d4739f45c443cd99920f322d2cb7b16ca10145c7439d89c24caa16cc0b70bc60e7416c800d14361104876880f1141155635191ac85b30e742f180b713d2503c98482ff0152338405d82d8873b02dc1ce8555079b203c1fc83cc8aab0e742f1800d143648da1e6c8a51d7a0f32242cc25276d0f3640788a511390e7640e80b726120bec6648beb0f721ec20f7cf2116a9061eb048e61185a0f342304179879a30b208cc02302321db208fc7251c1104662538554816f1b4c36880b7003a1d6c00d804b023200a478992711462105c8ad41199d6e02de36680b7103204640148179023e40543c58c2682f300a440c86d10d9a09347d787650f1628ac279411f816e04640148147023e299445188af1cfe286c366818723d205e45c592d516c22edc5a483d1160505e60c38695016e286c08c8029023e39fc53288af114647a49338029028e20640bc957716d62d4ca7c8d0106ee3604522417987a200a40a3881902f219bc6808a45148e29244e58d7513ee23bc6fe8e250dda12ac4b785a31d0e4cb20d0c03f1b3105e65b28b4d080a05e458b4187816e04640148147023e299445188af14362e645c28b6f16ae10141bb811f1cfe00a453288a317da051c4578a1b0f3905e6b208994828f1e342d0411f8052206436986d10d9a0bfc17d824924e21efc3c592b6823302dc50d86cd001a02dc08f814708aa1b345fb881914360b6c34a89e515ba2c645e98bb917d62fc4337817906923ebc26294b3148a291c4e58d7513ee176c2f686ed0de203040d081190b4e36620bcc66f0d9a2ee456e82db0d2a2db40c389d513e217bc70386ed0de203cc2d390991dca05e4397418794362904a5941479152367a08fc6cd016e286c00686cd17ee02dc40c8a1b0da21a540a3848517a62e5c5c18bf10cde340451f811f18ae093416c8764828f02dc0a388d1287e29920a3c0b71032051c3b78c26828f1b345dc8beb016e286c5c18b9717a62c6454c8bf710321a540a3824d18961d940c38b550f420c5427d8fc7079643cc7dd821512d233cc4a689950fa209ac5578de6830f02dc12688190eda13143b28a1b17061b345dc8bd317ee1b4434a81870f1e26bc4d689b30c662ea427983cb19e635544fa85af0a9e0c2c2f686f529da2cec07181c92739051e3668a1b17061a545b6811f132626b40a38b552a0e13140c341479436051c5c141878b421e3c73e8ba8828f1014552411f9aaa30845dc8b6d0bd6101426292712a0e088c8068b54816f02dc08f8029115e45ea08fc0b70d9a047c0068147145e43b20a3c8a9086e0fbc1df82fd1131047e05b917f13ca43b205bcd91101e02dc0148e7f11561e1475e40b78d9a02dc00680b71b22592c5f28bd3172e2f745f8872b29f902de6c886d10d9a1a5405b8c5d1b56051c011811f030e07bc1268445276507be5fb880f17062e5c5dc8be50e4a34fc5b64187901e0c9c121876b030e0a1c0c7c51510a1061e4078a5b060a224c427411f804611040b3811b023e401205bcd910b4a376c05b84450236503a05bcb830d9a2fdc34a839d030e02dc3928b970e822db44e98b3a830f2b9c36686330da61b4491181ef030e063c040819326ca195cb1e8cf89bb7110408d885c8b4b1e242d24d91a93648da6c0c9731aea0d4c87e85ea9aaf2dec3058b769a7f10141b88e0910b213144bc89510ecd34de18a8b569a33090c986476b8f1e1daa68acba709fe0622670c0a5015209249e44cdd8b7e2132667c8b3112d324e6078658990b110c4504c7580ae0a1a62ec78707f1315e12680ba8b5316a45764c27848e1ee21cfc39f0509303e2ca84a7255d2ffe1c98f7096472fb41eb8b8095d707341d445658aca157c3764ac78e4a2f9a55bc37316d92a8e9fa91109523493c5484a93a49e194c27a81bb19512a46327965d0ca528be1fc8a2e84ef1cb413b4a3b844635a251bcbe517e23bc4a3a4a33901e45d2517c80f1166144a0b1c163255d27e621c923485b3204416c854f09e63bbc93842d98a7a38e417d8a6484df0cac244826f05b127a640e9309112e10dc46849e5916645ea2d2c81d0b4925be5c48b5f156e2d1a486cb8528de2e62474c32d10a1211e0ef8e9e908b1e6c2a992af0102390a412c80727e1118e0ea84628253206c09447ef900e31ba3eec44526a91e765cc8b57204e2e123bcc37d16491d6e36886d3003d1d361ef84648e93509c93e92628e33510c2248d4b25211c1e5ca87cf17311a3e45593f08c930d5469b8d308bf751145be45e78da2) (ReplayFast.packedGroup 6 0x21da4e7ca730cba2f224c3c0a9014a0c941458d4b091103ee07d81df1e41234677682452519227e2c9859f0e3d224619982f105ea0efa435c9cd196626cc4f8850d1fc61bda366c215197a328406a80db22c90e6e30081030735119635e887310b62fd423288c32171119635e802902122e1c42d8bf50ac22dc44398465002a42e2232cbf507ae2f5c3378e5d148a259c58d8b3f149223bc5cd88cd06e211946e5898b1c1e033c0e48c770282040c9c746bd871e0e5435e810921522e6c5b88399167e2e1c1e58c3d0d9a2ef235ec399167e0e545cd836f1796216c5fa83df0cce0c2cabe89630d7a24f238cc85b17e91b365b88b9b167e04245c383cb0616258c610929f01c6353442d82948d7b0e6459f80d9072a2e6c42d87230e4a2fd45f08be922760f7c333814717ae0c2c97f896b219a33047508bac84b70f7c2088dbd02fa096c524467188aa55ba239c37f07be199c4e7421b92e605f2094cb5d04362caa039c07302521af401494e710b61fbc9f84129825259b433880730d7a04a47518473112e226c40c911108860032338c073114e227a2f3cad3109d11ce03986bd1a521c641cd81c1037a353465486590c3e2a9a1d6c01f28c504a6094847317d657341d6447397ca0eb4094882b2856179c03986bd2d050eb61d680730d7a4444094867108e634a2338c3ad222204a4338800d075a444409486cd17e22f9403986bd112e201ca3a482396362ca23adc43f11351d4e00f801b003a28c2366c0730d7a226c33f930687770c541148fc508cd0eb603986bd02520f341dd83ad17ca2f745c1872b127a267c51f89830f862fac4078d87113a2e5c20186cc8e3311d469443bb87762fc21e6c81d112d0eee03986bd23220f3440e9682875b04a403986bd0882226a094c0731162229c876411983be551a05bc6a3049d01ce03980b700520eec4088897115e4f241d6840f02321c648a188910252194c300875310d61d92094c073081e046405b802907764f244088897115e0eb438c844902521e2c3b2921f0ea7334c7e687b88e333d7c53f412980e602dc01483bb1022103c9e4938b023204a427992710ec64744351c2070f7104a620780290bce22bc09443bb80e60eb401480b70776209444b468f9e4a050228fc4a709e50eee1d6868f00e50eb642d807284372e2c5c98c4f0e4a42d20f7c9a30be101ce08c81ef17a6086c5c1807317e219bc1d6966d22220eec654810d0206147c5b643bb87760eb45e9807317e219bc10d8b8303de046405b91110d46043422383d714562cec06c8d5d03491a8e5b6821b1706046488883bb075a2f4c0398bf10cde07bc05b8a2b0a3f2cec1eb837507f303640d243bb875a2f4c0398bf10cde086c5c181ef016e4f2440884f108065a345cb8d0107a228fc64d90c6875b2f94a0a807384362e0c5e981ef016e0eec9fe8beb00e6486c40b854d19f6100cb3f898702922e5c26284e50f760f2c5d4828f075a39f2039c3bb04362f4c0f78119016e44440398a7f088e3bfc3ef810d195213145ee8e67172e4ff45c18bf90e460fe44bf8b3b23160d9c111836f0796036463e875287f3111c4684073a2222e0c5b680731952040c0e08b3b228251845cb407396da2e0c0398b97080a13141fc8bdd22224ff45f58bf90e46147c3ef874f141e26d473e8ba912fe1d6a28fd111146e3bfa1fcc6a322210eee10d8b8317a607bc05b83bb14de3bfc44b840311522e5c51a83f9195204143ad43f994de28ba1ddc0b703de04648888473228a48da10dc1ef023202dc10d920f07f22fc41dd8be50a3e2034a3a43f9887e226c90789d30e32483c888882305034e048c5421b823202dc4f48a1b17a627a45f8866f16da07bc08c80b7154a3bc45cb821b101a3bfc20195a7284236f452488ef08c20c1c1408e0d19510a06140858f07f22142552d0ed13d3046405b89e913a648da140c4f109de0a048884a93948226046e2890c946b29bca218efe8e33166438c4a2f8b2a1c6444b4a2ba7ea040c4bf8ca9152659cc27a48d191a2226a4fcd25d17b525fe081918e91a321e454947b199e22f32351d3c9145e2362250cb8f0d462e52239c1c1037a324c654439b80360e6a10dc1ef023202dc10d8473073507be3d88a2b001a3d7c3d88a2b016e00349e4938b0806204444b8b8317722f4c5fb8119222229fc4fc81c1036e2db45cb84a117e22344b20866f155e25c468087650ec6377c522822309e62cec4e58ecb0bb60dbc1bb80cf03dd12864fc8a7f279244440de938b080620445c193fd0cb22fac2988b6d172e2ee4a1083cb146a2a9460d83cb19e60cfc1a08cb316322b7454c8fcb1f762d5444a8217041e429432d88fb181a234c8b7823f12fe1282552c971132a3b2c552822316aa1d949ab876c912b32cc67988950bb12c0e0678f2093f34f2440889f893cb1fa44f24aaf90221e1c3c484f30f7249c4551c207049d29fe9e48811088e48d251bc897145f21e49834a2b8f62046405b89d31437286c55149d393a6444422191a91909286e40b854d18321964669815f27cd0eee1a4843f24360eec65a49d3902e1534afb82a90f751ec64e987b1146d25be4dc820304ad23f647f88fb11b625bc07888fc93eb201c667451f823202dc28f911093a71ec45e98b9717e219bc5f28dbd225e28fa239c47302ca00949574823a41e))) (q (q (ReplayFast.packedGroup 6 0x1da4014423d810634ea0d8caa9003a007c00d804b008a08f40398417160e49ac56581b11486216c94d86670ea65b2c50347538c4a4a620d8c23d00e62c1c129916d003a007c00d804b008a06c45038e15213e0874839865d0d2e451a0d8c5e3047a094c8b6841724d601cc5838f13003e007400d804513d6445427d81b120e628e410e86970ea52b2e11e841724d61c8c3c88a0700e62c1c554885b2536199cb64423d9e26007c00e801b008a08f44f5c793199508f69c7823d02122c1c4f58acb14861aac3a9ca43140e007400f801b04a62aa40258045096e3a4c51c821d0cba453c478872524d61d4c640c78520c92b2e4f58a07003a007c00d9115008a354c03e9073072e18a4a1449eb847a4e3c0848b07003a007c00d825322da012c0228e15213e087436d90730cba2b3c521862525e508f6129916d271e007c00d801d13d6106c88a83730096216c94d82151902258c6108353045a08f49354253803e007400d8253071634ba129c01d003e006c66a8253071e2b2c83980d924ca0dfc02580451cfe290c74a80291d36385431286db0bfd3a6e88a8aa91942281a74ac01d003e006c0258f130f0a1da273fc01d003e006c66a8acb20e649940258e7f047b1e1411e4e7fa71e007400f801b24d600a458386ab1cfe199c8e04e7f81b22aa400e801f0036012c0228d67099e281c70a8e9d043938563158e7e99ab4994565907306fe2aa400f801d003601cc20b88ab22022c1c4f591a302492b2e00f801d00360e4469749b988220dc44dc4aa98c12007400f801b008a2b2c521860f20e62aa400e801b003e0114025860922222b2c521860b043a18345038e7f004e183c8398cd506de0e5c1c8839924ca45b488a83151d2a1e2c9358215045a1c8c131894913fa33cc70a4e95803a007c00d8acb1486011402586090c1a4a645034e878d56388273fc79121912b2e304801f003a2b2a66accd5140e182400e801f0036012c022876f2531335666a877324d50bde00e801f05ed335600d8f13003a007c0258cd495372a6c4424d2997aa29bc6944e69899e4c645334d3d8c3e34f2732c1990d21395652d8a4d050539363378bf49c8b32d42ec4dab909e36ac42640ff820603fc16080469c8717f40e180989c83189471cc4e90f1617fc23880990386180a614c37d062a08542088d791c422944634822512ce267c1ed83dd0fa20d0c3938c289c5b47544424e2587920af2707c7cf1791383699487689adf35bc85e8103270537ee528888c867b183c19e4defa442029c7d881eb8e2e1c7c0c981ea9bcf231c3158ef29bcb01cc5b18b8d178a2f0c40091689bb72c140398b209b5f1a8434b8b7100e62d8a6d5c5cb01060cca1e7d41100e6333a0bcc3cf02f1366e5fa869b1791366698987b69b031e9431f4d5d9956346a69fc4a31ca934a659e8b9916de2fd45e481d70c321a6c7348d1a9a4f304451b85d8816f1ffc54780b70ec933ee3508d77125133e60338d0099e30ad44274ce1878a0efc0de8aba990b13cc9b48c8499a742a498894ee999f2f2465fc7c517852b7e56f8bae996b12dc5d54ca98b8e34ea64dcb6308222e32642c809109931f65978bb11c5a2e2a62ec6671731315e15a8d9a98971b14693412b9ca604aa623cbf52d6a221205ec24101791f8684687e10781309e6bc8411021e294260ccb650d362d8a607c3cb20fe372a569cee929de221a55fc0e302811c6638c8bf291cb1f446234719939613ecb4e8abf11ca2f5c2ec866f0e31239658b84fb2d3a23945698b9b17c21c4c3c28d8f055530363e78718957f2afc58bc85b28792afe30d8b3f0c2e2f5c27d969d11ca2b4c5cd8be10f0a363a472c8e507be1c62472c45512ce23943268abf16b123964b388e495a7272c4ff87230ee631e410a8b590c9a2cfc557c0d90c361772552c871179506160c28e4494ff13242668c0894df29cc5e4865d17a928de4e18ba10c362cca51ad03306d20d9c36286c11a9526e61ef8cbe9357182c32e869717b623c45d387970c62015c4788ba70e4646fc8a7888b898a4a12328c2690bdd11e63c68560859f070c36c400f800626ac2f785eb1b32003c26d404980ae0e4c50d82cf0c12189c3168048859f14b4b3384e326f5012623c80570726286c07d8f1303be012419589b905ae124a024c21f137211b402b8393143603ec789842d056607040ef813d019e06f40e2843908f23c9c137888b0092065c2718763090a1f7c3288fb908060b3a445c0cf037a071420180df0046222c3b184c50f722ee4aaa811f17c923a6abf940891171f7c3b084850a52367443f86512af23ee44458cb3139d03ee14582890656087a024cf1301f60122167c2cf1117293c4458bf288f309bc02b8393143611e423d8daf051626e47899667038210b421c81c5037a1824318862d0c4e04f454b821f019e020c03f80df00464c9c29487610f72154c32c8fb9059e293c7c48bf2859f32cc64585da84df015c1c98a1b06624f3c4dc8f1303be28d403f82cf05ae09bc2499667038204f406f9327146e1d8428888e8946f14a441f8f94946b015c1988393279e26e411f821e81f70e4c06e80fa946322a421c848c92df0e4c02b896f051528be5e486dd8f9e2f1236cc6d900e61b72515c1e51ead09c60398270939f273c2ed4a1b84860c9414549e989ce16dc29449d394e6) (ReplayFast.packedGroup 6 0x32ac67185d9186e435c72287c30faa1f5c31f8885095a1fac00950ef8dc229bc87792918c2e5b2a945c6c3112d096e1be825a98d31044634528594e6494e9298dbca4eb272c1064067967e2e6cab58067207d49ce03e8b4ca4d72ca45ba807d1685448e20d91229387270c81f8e930bb141d619782d120e949a605381e30d8a4912932c1b724891de69328779165549961c0837f1689498e36a92f4a3ef47dc5c7526197322cf45b78bd528c22e12615cb2b18562e3292ec81710320872600cb3117822e7c5b18c011695339e6738b06a4b72cd45e091171799323611f8c8ca4ab2de488b8b2892f72e644bd8b8e8a6b14d49a5525185f63ebc28f853ca48f106c8a14aaf964a12dc557523f9f8618fa919d233174535b61b383651ada008412852378d0e330a1b5c12f06d53b46768821ca46b10148a15233969e01f459a4a13810601fc3468a12a45712040ef916d1cd5489e75989dea44b185c565521f970e2e6c5ac89e717c1486e5bb8b8b1692279c5d9520396ea2d1c5c489e7174547f65a08b2700fa2d7a8f7d1ef16c52b2e32e8acaa3df2e7c5a58fc5166147ae05380a5105145f68be811b2c6a3aba8f1cb8d08162de2066c0cd013d477e3928b9306162cda855cb5d21562d6a08dc11b23164512411c82316b5475644c81c5112d31be10e86d9101e31ba083cb2b168a01f45c44047820e011a2fdc967256617ea57dc30115f5474e312878b09d2369c8e8c59f1c8547264578a1ca383226c21c821ca36b07a44648492818f029406343c39482276c43b8641079205241e14b518f8a2d428d9d18f113146c6244944726c20d928d6c32927a146866c193d7234146a60f491a58c5a1c82706ce0d0ec52bae3788aeb0dd94686363821c9d734ab44db8eb904394666939821ca32b071436c518b8d8e462a8c8c7832405463e2cf86d8a3171b2410e517b8b3645e60e1821c83df07bc4d0453f8a7e0e3c5f9453f848a1e2429f5177804a40028bac773245545b64018805043945ae9878832a2cb0df453b5163836e06d41b6515b8e4645563948236a2a701d433386dc9d2b029c74a439f8f2a0e7a8a1d0b506a530c661887b89ed7204c7b551419fae35e289dc89711323b14898c1c5043944ae1ef925aa24310ec8f7511d862a1dfc1315115814e02a422741f18c62015c3cb94291e32008c0f880a709f20d7a87ec69b145d43be5d387cf175543b63e8886aa1d33b045d34451878a0efc0de8450a1c31f9461150db97162d748a38b2a98932ec459991e118920d42864c44308820872863cb3523c62cda862cbdb23c62f8a583c5af160d42c660885d8988f311c5ef47e19e4a1f82857c2b1078942a621c8437043911be23793788e934dc40528748955308645549518a12b13bc843c5ff0d82390e3018e430bfd18565dc8b3b0c2a2ea283fc471013141ce59d861b175141a640988150439417e98d82fb209b10b410e5035810a1a341958e749d6b181c30084e90c711f8e0e28eb481431f8c5f5409f813e0282051ca5111d5028605180a1043940aeb4e9400a04f1ffc42890138ad61eda806c5c710993fde3ff884e9fd31e2477b4fe3a69e10b42474fd3848a1e2468f4fcb96b2425459f4fc581b2186c1b98ca09f570e5c31488729f4b18a40828603206a18027d0c87517ae3934a008f859396291472e44a78f0a427c7c287ff20ca1edc42684a726d108865de822118923fa27cfc667178d3e5e405880904393bee77d86069f1f1aac5e44f89901222cc7cb8ea29ef7139c7ca41ff9306278c1d883af0c7e07fc24f855d057e3fd27bbc7250e462cdca738b349eeb1e241274f7397e215245f94f718efe2d2a7b6c77f16ad3d865e28bb716722f445f686130d2e075c330902b1b793b0e2e48ec298eb22d48bd439f98ea0e7a7a3c02529213c4e34d8f3b1e0f0bbc0bd4c8fa2a2323c9054d778d5635dc8a84f03973601cc5c64eff933a28fa708c0572066041470881b903e13be603987b90f6e4c6c04193129de31b5c36a821c9ddf00fc020835715690bbe44282ef11113ba63c2878d0521343e1c98d0e9db7255446b815105cd3b3610e86c725553b2e355913e9d93231c4394ebd974e2ce47938b529d6f2ba45768b191e4e2bf2758c30b16362d72757c44704393a7e74f8b449d5b2e347dd8b4a9d3f085467e968a9d37510c44c859f11353a5605484509d2712dc5964e7fa38a2fba731c6131cc5393e2d790189c33307471349d780ae275a697ccab133a471260ecce71d810cf65ba8b9d165a0cf45af4b0783ae187437b47578d3629b2170cd2d0fee161c3ab41d192ba07441704aa9859a0a1a521c5470d062b8c7274a07a1261d4e84c86f085ef197465d42539dae21fa10ec01b222106c6460887e808b0cc44648d02804f268c2f7401f983a1d5a00ed20b0d56404a00dc01d003e006c022802710b61f3c94d404b9396445a022c75304a645b4521801d003e006c025804505ee281c70a81b124ca08745548e190c6241cc697938f00e62c1c32e86971cc5386600e801f0036012c02282f7140e1e4494c475385ee281c3c8801d003e006c02580450ea534be07692610d6d0bde00e801f00360bdc3c28029160e49ac8e08aa919ab199cb654acb9c32346a17bc4b715522b2c58382f724d61c8c42d929b1997199c8a74acb803a007c00d804b1e26)) (q (ReplayFast.packedGroup 6 0x2e041e4842f09190f865e88073178a19841f0836f073215645a943e197a21f544cd807321d62f145e8866110ea43a467c83e08fab01cc5e28661149a18c43ea4aff939646f2526c99b072201cc5e2866110e61e2c3ea499b80e6145c45788a3115a2e545f6899b15fe0e4467f843f149a1d741b388a1059e165c94a4aff874a0f822acc3df1ca10f865b58517178a2fb45e88661176e1a5c58a8a950c162b6c4ea89f11d1206242aa8fbf0de21bb407180f1098a07242d183e10bb212ac68a8f1926590f864e389cb133a291431f8641057a15640a983e121f52b6e5e28bed17a219848c24a4d99fe10fc126836702024d9c6a993a50ec5266e0398bc511462fb44578b95115a2f443308dbd148a272c28b8bb71da61ce4b53451790b6390428b899b11b24fc24cdcbed1c82145c0398bc5115e22b45ca8bd10cc21f566de8a45139643a228bc71116d6266c5268b5306e6216c5f795610a2e100c3ea4a939ae20cfa3eacbed17de2dac5a9837315ce0e5c5d38109178a199c3ea8bd1118e07a48ce848d019e0f240d247d5896e1f5430b8729229d29363c681851b1e2f4228bc62910b62fb43888b6b174e2fbc66b89ab07ce2c8c3ed8cb3162a2b6454a8109096e2f1433385df13be1f6428b49ab99e642b44ef499b8e222dac5f78629162a2b6454a8b9526620dc442d8bed02fa0f7c4b390ad162521be10a8f9d108b05f41ef8f528e230e44314903317fa211456d8710908b18a45fe84f1206607146a34363a70e10cc3b4907f06c64dda388d39f0bfa11320e6c1c5049106165f7818516721c443c6879700522e9c5e2865d10b607345f6418597de1b841cc8843178a1a6c32e88450f2e33ac7848057030a09b45b58bdb0e46401c4ef8fdd13422f8c5278b81134a4e448e293391d9d21164218bc50cba2fbc87489c7108a59bc5ed48459956197434d8b1515b21d1c23c885b16d62fb479d87c52575210e014849929363d7c0a3821c8e232fbc3708b3901b2216c5f695770e222e9c02d81cd178a00a40848b232a2229140d2896706ea068c5b588418416210a0e6c61915b22a5434d9117138e32cc4e58cab13e2291437882bd039a0f9478347118dc2216cabb8bed16722fbc1368bdb00521c8c5e29117138e272c7b78cab133a29148f48e2523891a3e4d58bb68bd30a341448a4d05e60cdc04187bd262612122e7c7470051137e4628ef6856f45dc07d42959f2e1d9a10fc21f010645c213fd433164e0dfc5ae425d85160a248bb832d043d058e5b28daf16c10326014805d019209743ef8d1902c50976014878d00ba0324136807308f20974084885b056e1934a4d41638f1a09b40398cdf0eca1d8c11f84e3013e058c35f8dd8819300a43c682951a323584039810900521e3402e825d04fe0874064949b10b601cc63b85cf029217a2064c78d073218bc7fe86bb00f2173c327879b01921c440a0427f80ba0e64014878d00e6029c26f862f0c9a078435f827f192606ec34744df80e600a402e8499052a09743c6810910b601cca08901519a61d943b18223098a21045288a4f12e6290426f8cfb25a92106a0894591f061f14a0445e9a822334cb478a93149e3e0c494934728110a5612e805d005201cc084885b0fbe526c3268f97052a0adc24cc629020617a215bd41115a6293c5208dc525350a561cc810119c909ee35c90951a9a0c84422425d80ba216c12e8629002a4fc2136d1d300c9097642d805d27e208ae014878d1b1e0e640398109118a0cc4b6192810c9e194c4c58d89299e08740de8d0e80bb00a43c6885b00e6526c02e8395118a0cc44c5822b0486379c94096c30ca6193c77e8d89092206f410e4243802a1c4c31a422b8052262c23c8331118a0e5400a878d0c42189463b96c300b6087442789eb0d9e1d84a43865280bb526c0148499048601746d3936b0d9e3e5a02ec029093211e4a4d878d00ba0c9c136805d00b6097413d949b064e01cc084832d056e090c104405d80b6090c014849908f2526c3c6828b050e08ac012805d05821b3c039810910d22114300422b8052087c04182950c421ae46a6822b0642266a14ac36f00e60424669885b052a5abc6e29171215629044378cd6848700a424c847929361e3411f824304d90976014849908f2526c3c6832704ba0a2411f826d805201cc084885b253e31dc9cf821d19a2390c07186090c425abc6e28a45123e1f14aa1425da93601cc0848029093211e4669878d10b609b498687df108221cc31082952d5e09746e2449980521e34039810910b64a8402d8499071e09144218dad22ee0b4c10f449999a612645c38b3f17ea5a745de8aff16e1126665c92ab19ee3ea41ef830b24be259c5da849916ed4aae5ae943302514a8642d92a1293600a43c6807302124aac31588c30b9221cc23c92b70fbe3e5c56986bf1972293c38b8a410cb655ba65cccb916794ade3b2827310a94aaeb578dc5147e32ac3e29458a54300a43c6807308ca18ac14a4cb9958e2eec5cc8cb916dd4a7e01092a1043a4df4238929ea5431b3c0b1529f80f24d8a0b1c023014e058a94dcac727b53c4e2778762879b226c03483cd0faf110c10e425585fe09523eac6e121fa29bc30b87d517da2a5456c8b6b16a643a41b989c713a232cc10a8cab12da27c419f87db1e251f5630b8e2713e627c44f789cb13b6) (ReplayFast.packedGroup 6 0x189c3024d8997ea5ad42ce8886925f19744974d7197922f5434b8bba99ab00ec66a4c479b36311a6a9c8852112520a68cc03b16712b6e5968b3315b6411a013cbc916de531459e8bbb12ee03b430786ab004d34563338ace8b3b16745fa4a95952a2b6458a8bed17de00ec59c8b6b266234345ca4d139de2089c00d4cff915e367c67c92ad0dae006a67cc8af1b3e225c44d88170872006a675c0cf01c6050a66acf61172932e690a95310bde36fc0768b2c993f26dc2238ecc992722b4617844308823b32617c8ad1136226440c918a96471aac5b0841117152b6e599869b16612b5e7268bd6957f19bc81f45a18b421a3a51ad4e129891b9ea58916a8d1f08744098cde8673187c64f41098bc61b8434b868f280503f61658fda807704245d383390c5e18a407e803b17b62f445db8bc50cba1a5c478433990b60ce407e803b178a2fb43338109174e5b2c5ed4339867204245d386170c1a2f445db8d8f251e1b9a19cc109174e0ce45db860d01fa2f6c01d8bc519aa2fb219cc33901fa00ec5e28bed0cce04245d38bdb251e4a445e84a19820a0e4457394f128510ce65f680fd00762f140848ba717b61b9c19c8a19176e3e940828397146929360828a3486731b9c3b7833894332fbc33384cf0c1a289c4cdd18513a90ce619c840301fa00ec0848bdb133643bc5e8499b872e2fb407e803b178a2f6c46381e9091a0f24b6b82bc86732dac5f78bed01fa00ec5e28109174e2f6c49c8bb70e46267c49e89df148a27ec66b82bd067231e249cc6ab21a24542373cb9517de03f401d8bc517da199c0848bdb162a2b6454a8dbd148a25cc6ba86e716d60e4449c840306ce408c0718bb70d5651e249cca95162a2fb456c8b9517de03f401d8bc517b6199c6de8a4512e61b9c5b58a3f1956447c44495e3176d10263958a2d08111a3e0398bc4821303f408486c901fa2f6c08b868f12722daa170c775045a25244b88a09149e098c8e6945305c23c5249cc4fb162a2a5442d8bed0e46199c4ef899f1292293c4f18a450fb21f6c15e8ea52a220f2447f88f700a622ec5a98ebd1bce22bc73f8bd0917708b41b9877522651a3e364868f0e2b0e5c457843506ca226c44c8f7d0b3e49f2347c68f0c621b241cb885b17da18ec5f78715117650bc6b180e317a22edc30586b715b6275245dc0fd0c621b243478715176e2fbc5a9839710b62fb45ed8b1515b22a5446381e9117647a421491b106ca12441f593609177199c35582150eea1c8c4ef89a110b228244d2896d28a6585432090f70fb61f64437c14f185d1c561cb885b020a358c51a94308d1f1b2407e8f271bce22bc5e881850d1d1b2607e8bdb172a3e7401d83df0e462f142acd1490579145e1bb85588437086c81444cb86ee28621d6ccff087e22b444d88990d921b1c93e410980762f1207ec517176e03f41d6803517da22e438a403590de2e541d680350a2e2edc3a383df0996259c084847916d656f44cf410992ce0f7c5f78b1515b22d4cb5b837d042a04241a38bc50ba61aac88f82bd0f8a105495d8a3e90df0eb407e8517176e231c38ac60b17a10eb628b80350e2a500c5e883ad196627c44e389cb17de2edc08b8ad91f3a355435b8a4519563b94337892905de344c6de86f1035a426238ac3ad139603f446388b917da132e5ca8a45006a2fbc1ef82bd178a04245c096271f010eb607e83ad11762fb428b8035118e500c5e8839717de2edcabb8dfd0bb612ac06784b7174e18c43c584cb13aa290456d81092a21132e35b85eb01c613140a087630a4a077c2c98098875b2e5407e803517de145c5db8747022e2c5456c8a95075a12ac25b8ba70c62216c5f688cd09962f140849561073211e44eb805716d61c549e389b889970f7c355911f057a104420a8413148a28fc6ba8d13001d0eb62ec85dd019e3e7432d8b9501fa00d45f78b1515b22a5443a8667119a2f143178109170255847748399019211e42d0954516d60eb47ae81e1157d03f601a8bef0a2e2edc437839121d62e9c30684b710b62fb423c80fd0bb2199c5e281092ac103f64378a95162a145c5db803517de0e448758ba710b62fb423c8b530c1a2b644e389cb1aaa291426587d90fb603f45ca837d2c3103f64378391152a2c5428b8bb7006a2fbc1a490eb174e12dc42d8bed0ce62f4423c8b53042a18bc3e28be313a225b44e38d5515ce18347be81e9233a051406780e301fa4e141a28db12416037c1e48b2315ae40c45e246738c1a1a843378dfd138e32cc4e58cab13e2291444482ef0ce621dc49c842490df00d45f78b1515b22a545b5899b172a4cc4526836f073221bc5a94a4d9f3a145c5b5899b21d62e9c25b8b95006a2fbc5db8a4d0c5e2f446bd8c351bf929365b5899b006a4cc45ca8bef162a2b6454a88730f1a0dc45a98a19842a21124cdc03517de145c5db811708aa0e5c42d90eb174e183425b899b1b1e1e345a98ae706e646740678ca093372fb456c8bd12aee37f43a9c6a1138e32cc4e58cab1a2627c47728ee305de1d4a01ac0351f391f5610a893d143100d643a803507c3539c9f8403593360f845ca8035086a29947bf403597a2145c5db83e1172a182c4cd839700e62f14330869710ea045c5b58adb13aa27c40c486f1098a072401a8b531d7a1e3425b914f0ec61c944088be2806b0dcc10a80351526)))) (q (q (q (ReplayFast.packedGroup 6 0x208a190cb2916ea18241258b7302d21e1406c88c510b62e143e28b7f0ffe3bdc5a183811941092e5bd885b14162e12087c10f0dc2374a10dc5dd1ca6049a087c169021e1e147c9410f96f6196c0b48a7515ea2ae410d8b770c424a3c42d9095170e2e143338b790d72353419080e3084a2dcc1258b5b19a60dc4087817c849705a4085810d04960b043b29385275d109635c8621118e558c38d421b84361094317887116e6354c59480d900b62dd430685e302d22d6c1ba80ed10d249ac15b84b7044639ba438c4250c5e248c594866716f201cc72d8b86884b086c5ba860d0bc605a453a8af51572216c5c286670cf219dc5bc8073170e10945b98f2f18062d6c669887106e205f4422822303ea259c4b98d750eca40048fa87df092a23f4443901123cd3cbe42d8b73170a2ca472dd25f06c510966c788c710e60e54935421b8cb605a442d8b8504362dcc6c78de7084a47a210dc1690c56216c5c2866716f2307c5bb821b1aa70d241b14d118d66344260fc4e91e5d300e1a4921117f70d8c5bb421b8cce2de40398b8708aa05a453a8af515722d6c669837104362114686822304162ca43b287df110e47ec5a1839917f52e063148a1896fb327c6174871970e2d6c53a8af515722dcc669821a89ef1a5c72d887082d313dc7bf81688ce3403c87044f79efe2d6c7ae84f70ce2216c5c2926b0e2647a227bc4f71eba00a45bc8b2910b62e14333956f148a036493a44f79efe2d6c7ae8b290c3618645ba8b7b09ee19c61c5885b0032529227bcf5d1652036430c8b7b0c1e2ddc30d8b751efe2d6c0148671170e2df45bc8af515722dcc7d38b4324ee1dd48b28a091442293ca298da509ee2e046a987e5062a1ac441b87d1183d13de5b9837f10b613dc5c2912b180655ba7d3d34111863e4a7bfcf5d165200a45be8b790e460d247d38f7f0c362dd449e89631096208c93b8de72a6a248a7bfc02916f23d745948b7d0e463dfc06c8fa9927a271c2ed4fa796f619745be8f9d8e4603ba7aec0290ce22e1c5be8f9d1f4e2dcc5be872314ea2bd455c885b1eb93e9e7d3862916b60e445ad8a4d02d13e9e3388b8716fa00a47ce8b730e462ddc53a8af51572216c1b18f5d81962e12338c02916f22df43918f5d024a199c7d38b29133e29143e786711702427c5b94fa79fb22ddc94780ef16f53d767ae91e902493d765ba8f5d0c2e18345bd928f16ed3d760148b7910b62e1433388ab16ea12dc2ec87c5138e2dfc6aa899d1ae6200434a88990c7e58e4298948f1eb93e765bc8723170e3e9c5ba87731f3a2ddc314885b170a47a400a92772b9d3e9e84f8f929f3b1aac4788f7f8cce248a7b0cb75148a2e0c4b98f7f1ec22de27bfc78d00e603245c38fd31a3e2d6c1118b0a9ec329144e586611d8130ee0f483890921162e8be8801187650fc8ea844885c7162c17189069ebb1b5436b931c808f092c0234ee1882a3b826f6c7ed0826221a6abc8ad0716468421a962b06020d921b1c3631f2613de5ad885b170a199c5bc802908f2196c0b488c30f0a10941c8862f10e510963c288c300b249ac70a862b0b9213f4273871718ae06e498e43638bc6216c5c2816916b60d8c59491e1139629146de91e916e60e2c00c824324d50d8e42d8b8502d20d8c5b995351b7a29144b38f930c9a2d0c93b837d067d0d8e8f48d8f0ede1e1484f864d16fa2dd493b872309ed05a65ad8b7b1fda21d45c1955b02d2294452789cb148219c45b9836316ee47846fe8b29096e2dd484f91e886c721d4aad8b7b06c61b6c594925501b200a47508e4116e905a67f688751706556c5bd8b5b02d201cc1b18b771aae1094364c8af2cd210d444c92db231d10965bd8b790d2e21d4aad8b731b7a45645228a471652272c6ba89f71bfa3b042f586ed09562dd426285a30f9e1b243c886310a490d8e0398363086a4a245b986d51b7a29144e590f524a90d8e7d3836306ce21a443186010dae4cca1b1c10d263a03ac8f441699fda21d45c1955b16f62d6c53a8af5170e3d845bb86db165218645058b7307160d8c1b3836502d22de492a869b1966272c44482ef0fb227c452288771eba10920b4c10d00520934125931d02161b2c6f6816886c7100c44486950d362de40148363270e21942ff46db87221c443148105204600a430190330b36071436d4f61970e29d457a8ab90c161a8449484031ec22ca41c8836701c61adc4ea8d751966325c86b8dfd0fb63b948a54f618d42182c50591e116e6271c1c58d5520d52a6e34a85fd15353d76353924c9b0758d48b48387086a360c406917906cd38461c686271c213c5606a83429e0f229c64f89b71dfb462c44d4e9b99921e246768e9b03993b8e4a282369d9b187c8434ebd9146226274fc12b0bb50eee5ea85af17d90dde1bb83ba845f57e411747798ef23a7a50cc7111431086e1b8821a88ff220423f4cb98bc632e267dc60b19f531a61b88c68948701cc5214c0f86e2303a69fc0251a7d34d642d8d349cff0dfc895446580e61192726c81119bd0ef60b083bc83a718640e949e58ee227920b3c8110f6d056e0398fee813f056c04f416182c2027a085c10b013d037606e809e81bf059c04f40bf817e027a011c02301bd05ae011816a804300840b5411580420452712c4471a95371659882bd167936c63338b4a98bb31745c64daf89ca) (ReplayFast.packedGroup 6 0x36ac58f88ca9d9304347644f31831e1d92791c18f049a1d94755cf8110ea37a63c2940e963f109c08747679f02063c43a8b1f281d0a563c482450ecd063e43a940f1f023e5c0c79347021a1c4467b8c4b29b6109c0b4843d06ce0e2c5059584831f063c7c08875100e50443ef803729b637a43088a4f29b619bc8c2418f9f023e6c7cb803708f205ae27d8ae7008e0404317839103c20512091cf810f0a21d43898d8f0f8a2e4c95c404796a201f467b40379f024dbc01b88091ef500de9b780371d564d1c0c78f810f0e21d402384e30ec602643ef880728223e6c09194db00da37a40b48a4f087a29041b3838b2109048e70a851300b1011e7c0936f0f0e011c0b58f97024608720b5c18f02d6016443a8295281e3e0470a810f077b109ca6d42959f021e1c6f8843d077905ae7c0803702d621d414a83670722503a14ac18f1f021e1c43a8f61052a111ca1a42959f2e352c3b3416b82d63c8c1b3416b8f0e37c40b5836d049a0ef410e416b86ba10f414a4047a6de21d47c080471e6205aa7b0c8751f023cc6a07851391860e44875416b806e3e043c394db1f360e441b38427049210f40b44047898a4dbc43a8cf7008e503c755934702d6536a160c6611e6217aa0b5c42702d2184c7c08875081e19bc55f8ccf138e272c6aa8a45144e36f4a08816b2b09011e0c780591f0221d42e48047281e1ccc31588c3043a44f40dc93d50981011e7c0818f00b221d4a0785c90c56230c7bf40379d5621d40c78f810f0e3d8426284e709c6011cac282c119ee016401b940f0a261ccc31585c9118645ec7bfd4cb2279144e071934710ea536c1678613255e333c34b86611e6217b2160c1010582576a023cf6109c6139c43a8f810f0e503c6a988c50716144c02383649ec33aac0c78f810f0e3d8408080590ec61f7c403887519ee038c9a38f811efe3854a074f7f90ea5044a6d8613003a333c766940e9ec33e047cb8f949d573e043c384e91be23d840868eaa9ec321d427486030c4a503a0c7cf8110ea063c1c7940e9ebb00cc7c0418f848a4cf43c38eed19ca070410e8f9705ea34240c7876a9ca322ccae54ca7832e1a4a449c6cf0d9608723eec875084e503a3d4c84f1ec620a2213c875084e2e4c5a883d70f52333c3308e508f53109c370807300d9109e43a87a928223d849a384272b0a1f740648cce884f21d43d494111ec24d1c7c087930662231400a8fab10ae18242d1805d0cde333c34d84268f533e0445587930f52561477b88071d663dba3d4c87500e6333c7c088ab0f260f5c1d287dd0f524d1a3eecf5d0fba0dfc67b47a990ea01cc6678ca7147e267452286611f021a5c4cf863f1d661ea44039173109e00cc1118307276a224c5434f618dc2356c3378f810f260f5c2a492bf0fbe137cac247dd8fba4dbc7ae8cf70c3a468a7aecf8110ea18a478990b7276a22ac89194108fbb3e043c9866107ae21d431287dd2b0a069406c8cf71e4e3c4c03288ab276a3acc58994108fbb3e0484f8cf70c32468a20bc78511561f7440387ef19da21342238591082d3cbe49e8a3f12453c4e32690b711561b6a766c073081e032403681689d9321d4625940e9d573e5c789810a8a273e5c289821c9cdf13bc278810d0582042a6e9c38d1ba5396e30185ff020641fa729c5730b9503fe27784f101fd384e7cb88509ba7041467244eb8f8a1f6c2754d5b8d42536a66ec6b524752e4e6ad8b51172633749f88373276a503c4628dd30f0a3df47cb884d259a1d8c2c7821c9ba7356c66e8b9327e22d44a0788c506e64ed484f936f15ce374c7598d93098700a466786670f8a085425b84c31769374e70990b30e2a3e926adcb9319ba4fc45638b572b22503c84f8bab0f02573a6a9c431086608725c9cb9316ae0df45cc4d2d94de23c25c9cb510f8a0df45c94cdd99ba33dc1c08b5099bb2d5c1c08b3c913b462c44e4a1d8f0e33720b5c8b3100e2872010c16b037600820b5d55f037605aa687c4f10bfd329620c94c32315305637686f10ac6356a3fbcd2d0fee3aaa601d28d06c92fee0b48b8296ff19fca564b7b94b61ee25bbc7f719492dd645988011132225c3db859721512dce3ff8b5b9a3e179c7e64b438f120cc477b8851119215ea594c6b1082a222253ac1e91192343a491c3df057921c68548ef11135019603284e923a23052420c4e91d99208e2188cae8a2f17244648c571f2e337a1f4c24524ae0e1c946436381b24a12190c38b1d91092e2cb919482d3248c8f4810f86c605a43c2824b16520c845b9885b170a043c57a8ab907be0dc428b8dbd0e9a2a4c5a18a45214a19344e58b7b1bfa3d841368b76864305a45ad871117f5092e1b18b730642216c5c281690f0a043c12588c310e60fa45ad838f24ee50dc6de43e986c62dcc06c885b170a043c3a64363864205a43c2810f118a00544398b4324ee0e5c1c58b2916b6212c7e2896b16ea330472091e116ed0c860878a7515ea0c8431586310c4a2dec5948b7704962dcc462903f138e30841b183e906ea313c34a86a10806226c5c343218c122dd4190862f0c522ddc5bd811710b62e140b48785021e2ae425b8dfd139629144118455118a0d8c3a9914f170e3f7c67692c70fdd208e42d8b85021e55ba190c85b170a043c0b48b2900b60c843108b7723c227444b6926b0e262dcca9a8e7f1082)) (q (ReplayFast.packedGroup 6 0x2e740878ad4962322b425e8efc95ab18847e84acb915a292e9aa8efc879b1884315810f17390cd645683cd066a462a50cc29102d1239e3c68d609197292c611425d871e091412e47dd92aa257a3ebc80d008f1f5c44d403790ea503c01b8029199e199c02387c51d664524acd47558f221724315885710e618469728dee89d7199c8c244c392fe0872213c4151e710eb6362927a85db1d54176874e821f0eb40878875276a011cac283df19ee00dc759827a877b490443b425f915612f49318d12821f12dc023958507be1d9c01b8773021e4d1c3148875075a4ed412f8ccf1d663e04656821516a2193485b94db1156185c5659410875b0ef41d643cf8102171c2ba9052877b21d412f8ccf021e4d1c02395850c1218a4310836319ed0eb6087934709f63e041d68f1314310eb643a825f199e011cac28cf701b2199c30d9252821f21d40878ccf04bf00dc014410f90ea043c9da8767099e00dc759825f25462d4212fc25f29b621d408793b50ece133c01b8eb31f0219348b08cf684bf21d43b384cf008e561430886a10d2e0f3a087c10f0ece133c023958510ea097ca6d83ad2822356c0648611199d0eb621381690ece133c02395851f0221d403988ab087e333c7a2861084bf1f145888ad50fb6043c1c78f810f2618343b384cf09f6011cac288e70fb221d432680c919ee016c667837f22ea4a4c8d18169075a5042087c5e3006e13ec6c98b511d6621d4261404790ea503c01b8029199e199c7598f81077a504402394db04be310c087425f918a12f48c5825e808f21d4a0783bd282200dc0148ccf0cce011c7c088c50ece3acc37087dd02d2472425e842f04be203400d8c6f268e0b3c0df860b23724ed48a38cf71c12427ca2a43bd90ea503c01b8029199e199c0238eb31f0222041de94db09d62d44465876f0f224dbc58fc6171d7d232e43a940f006e00a466780471f02231475990030fbe21342d188cb0c121864439839719ed232e3338d49230a27c2275c881118a1e4c1ca833111963bdc42b81c90fbe168c6a043bd90ea503c7c084eb077a379c38944eb90ea503c3e280370052333c3338f81213e13ac9b743bd96a221d4a0780371f02231467b805900fa4dbc3c885c90e6618ac853884d1f6220a2023cf8110ea503c01b8695077a50440148ccf0d36199ca6d90a70f8a4dbc38984eb008d0ef67c08875281e1a54462825f021e0ef467b8073199e199c58f94db214e4dbc30d84b71f0a176258fc8751f02503c34a88c504be2c7a1dec87500e6333ca078f81006e427c9b787c50cce13ac1de48cb86623bdc3d483030921208e3358f3e8ecf00dca20475f8b823942275cbd90ee612dc84f83970c9a2b9c8ce80cf0bbe2734629941c80373c7c93191af003509ee67e8b1a806f21d47c0940f0f0a13ac01b958504f633dc6c78ecc84f721d4a07875f14a2259c27580c9172644945a840378ebe21d4a0784eb01922d447c0827b100e504401b91fb27691d7e2758875006e4ed47c0827b100e50443ef940f182e13b6207816889d721d401b93b51f0209ec40394111f2e06743ef87d9199e13b467b875f148a294444288870d5e108475284ea8ebf259c4e58875006e4ed41ba80d90cce38ac31ac7430bbd13b643a940f1f021e1466784ed2b0a231413d880728221f7c6c7909f1f5629bc9a39015230a293c61144ed90ea00dc9da8f8104f6201ca0887df0822221c5278a41124509ee43a940f1f0209ec46194db118a561401b93b509da50447669085199e16566ae8a3e84f721d401b93b509da50447c0940f0f0a213c42683070b4609ec0b4859529b618d47668ccf0eca088c3af8873072e5614ac383df150d1d7e43a940f0c5218c49a3901926dd18d643a941119ee536c43a940f0ebe4dbc30e86351b551d7ea6d8875006e4ed4a078e41268e3b345378d5b228d18d66a4804b809627ca2cac875281e09ec0b48f810f0a213c183884d006e4ed42e4840f26de333c2ca8cf70c360dd406c820d138e274449e896d0e7638aa2cac875281e3e0401b93b509da50443c28d8f2b0a561c3b283df0b2909ee7c08875281e1e144278307109a00dc9da84ed2822106c3ee94db0b924dbc1eb827b19ee363cac287650b2b088c543427b90ea503c7c083d7074a1e1401b93b5187a186c1ba93472346188413d8cce89db3e0443a940f0f0a22ac42684ed29b62c7c45583cd0b2244ea276cf8110ea503c3c288ab109e0ad40b5418f91623b140b5d18b112d048e2168f54806f21d4a07816b0716208c0b5875f031e00dc27d8f810f0a0e2c462884d10e61d8c2c7821d02463df431a416b90ea05aca0744778b361654327416b91961d9c0c780371f021e1427692cd043a11dc087816b00d911de2768f810f0a063c01b84fb0ebe232c64292cd043a009423b4de98cce359a308c611058111de21e8785259a39e423b884f03762982642c78509e61d8a276cf810f0a063c3b18f810f0a232cac2875f268e21d43b39411006e13ec26284ed190a230ca6d8d5b00da184416081691b57103c66748cb831e3d723b3cf81082e3e6a3afc8cb0ece3e0443a875f1e860db46f48e6e8ebf1d9c465810d06da1d7c1228367014a13c40c7803709f63e047cd838b1896218c6d548cb9d561d9c9c3887509e23c8c10e8447087a063c01b84fb1f023cc41228ec929b6) (ReplayFast.packedGroup 6 0x2f643158791118621cc1e783910b92216c04c8d9d1a7e128c0148e151cca04c409c86030e3e17ec44f884c97b30f3c3158791118621cc2e4885b256244f409c87210e3e166c11e8c2f18ae087435f8bd8985f1e4446185c90c5621cc1e7913d02721c8411e885b00522f66348807f1a7517ee34a86df0b12213490f87df19a617ec6fd43cf8b92230c3c8862b00b2385429784a3079e13020bec41117b205f488f8bc097b32a045d78b01158a2d24333825a82fb10440be911f169505f620891fb189a45444b98b0515922a140be444796fa4b3466f8863088e4b6445048d591aa073475e4ba5915e2df644c92c7112d2da62cd88d484931d8c27886011142070412447c39b7a1f0c7c64b518d2a1bca59bc6971cc52c464e38d552415072e20a81cb1a612c3632e90e895df5ad45ef4acb97222b445868a8d16ce562c2654a4b820a408c90482b12b9236bc9c685970f7d26f61eb8b1a8e5f1cbc52248ad8c4218a4539833d00bb29cc002865b00ba22b2449c78d028e1ffc63b88931522087202ec78d131631dc02e8893043a1ffc54848ad90ea598a447c7ff0f7120be2598744904b20143dc48198f1e36b23fdcb29120e473c4de47e98d2e1a84781469fa1c2387c6b2450b8f1e3582239c6611f0d110644b889908823bc21f0d18b008d0cf603684ec866b2f1488b8d1883cf05a4148908a82531fa434f409983ce04a404c88ad067a201c40e881b1596462c19a821c867b04a4092833d2336462a19ec12503ce04a404c88ad11360c0c1218335252e087219ac0a724c9090e6b9803683cf04a40f3918b1032203ca4d41ff87920f5c1df816883cf04a40ff88ad01323bcc039885b11364f5c6d18303043a16f444f871725ee079c02c86910aea149a0ffc1ff066a324c28541ff90b604a40ff88250a1607fe0b4812903fe0c0c04c88ad16fa539c4008449024a06dca9a871b0cb6090c793827f067a0f365228876867b259c4cf834101b23dda121c7cf048507fe456889a835f0c0ca5d4129915a07bc0b48073025206bc42d928f024a226444b83d708061a548c58437067a0f343918ad1151a2c345e093dd17662e440ff84731e4e17ea1e6c43700e605a44cf893d13c6258c1e68ead0cce18fc298948f006d0f361eb88ad0f2e1f3c7588ec31a310cf6039816907ae026445683cd0e46277c4b8833d07c22d8490d87cf04f6346485b8b2e867b223c5c4833d0ef31f3c326803a87c31c8c85f43cd95a22a345868bc117464f745d984b70c1a453c2ec89cb03fd06be45681ae84872e545a989e717b507be44c88970882462a0d7c8972c56462a094c12910b622b444b92c70f0a0f82094c8ad1131043e1168aef1c5102660d7810f115a02642228447231601a410e4099835e539c1218169021e18ac31786210c1222b442d886503de0f3404c8f77025102661ba8098879b06bca738621079a2eea0f7c07316be2d8c5b490c3096e1c9466541298c5618bc304807316623a4c8a7866710b62cf204cc40301da313c0f7897112ee33cc4d18e070be21a542628069013210e409483cb23bd06be310862b0c5e18240d78b9d165e2ecc363c0d90b271c8c25b8a9e835f06bc4568b7d0a1700dc09244098cce3402134c3cb187906be37086090c4218bc315810f0806164c3bc81af0e4609a43639226835f216c4158971135e27545048cb90d2a35cc52581af165a3d6c5af41afa25232e439184cf0ee617c4176850b192206bc48585b511ee4ee426784091dbe01423bcc85b00e62e8c59a93dd096e453c8838eb313aa1b1e6b986951971164e08784030c5618bc2c98ba3166a2d9c25b91072041164e39189df115a1824310862f0c561b1c90385930ef232e434a810f080625c450487fb1eb62cb23fdcdf71fe11de65af84b7099e33a44d78a09105e3fc2363cbdb0d8e164e39182688487090c456810f0882462c44b8443043a164c21f84030c4218bc42d94a88487043c2218441043a22b48c58897101a324c21f83350c4218ac3178243141e268c36393510d8e2d447a746c7aa7a2eda121c10f0886110410e88ad2316225c4068593087e100c317862104862edc59c87fb16d5090e3108c9326a218ac19a8621021e10bc2218441043a22b48c58897101a324ca38862f080610fc3e18bd9166e292c5b489dd06f225e4b42410f8c4218ac3178609115a30bc0878243066a2264588889b2cf6462c36382fd0ef2226c34a81251972275465989a300e649bc86290c723c2199c56f8bc3262a2e7a3bccef52665090e6178243174a1de25f1cbc123462cd25d2c82b1f012e4e5a591a316492d463e18a4b974a2cdc8d38b688ef3090c4158c2f0c4218ac565877910b6457cb148be68ef32b2c92141ef90b207bc4bc84c51e1d090e45682430ef2292c5ed47798c562e9c6178be3021e22b4395877327e23af444d87df0d2a44fa121cc2f10b6090c01b8be684872d440b4810f0c5618bc310860900e61de45e08b3510b62f7c8d1847307022e441218b4e96a322b4676447397be11cc59a4ad581b22cc23bcc10f0e5622b4317862b15aa2d4412c81690c5e355c4f3877896a3216c087862b0c5e016c30488ad00e62d445c987931a123bf25c9c85b16ae2c946d88fd896a30dbc1c5838f18562d5c5a5847316492b5639586090e8e26844d18f451971043e61786210c56))) (q (q (ReplayFast.packedGroup 6 0x2f441e98bc48ac3321c5a08375164902460488154881315844bd8a410f9e2b0c4628a410ac21f3c2048ac390ea55dc72e440987ae33cc204802914821f3c627856107ae21d41d29439137b1ffc33ccb5b0f7115864bd88c7081200a46078cf319660f5c56187cf189e363c43986090c5615845348aad1d262cb42ec8e8f0bba277c33c80d522cd15866798ac3118e0f5c62788730c56182465980d9137a41c464285610e262daa642ce0b168d313e3c2878d1a3241c45a94ac386de0e541cb8c9092f71024014817719e6290465983d710ea0e944bd87cf172a1e144618c8510e60dbc1a08ac301b22d146278b2a990b18ac310862f17122e2c97d8b2a881305dc52088750812317472e4409948210246424c9187ae0d04561903c881310247f08cf31922363c3c286dc99230f5c59889bd20e22d8c23c8b4a990b21d4546ca6f1cb910266748a8d15a22f043e287d90fb6303c4c08cf307ae277c64b87270e763fd417390f7239505de4c0840b2bb20a3c0bb803708aa33cc52083d71f820c2c15e8409111e00a2204ccf314820f5c43a8ead177e19346e243d98f4600da0bbca411b7a26042058d3302ee15a4aec83d9181e33cc1eb8c85005a030c48188fb12b6249c2048155012242444ef4c8586820dfc3e78d1882d74f5c8b68d9f02d5315e3e78b14981f290472e8cf30cde199c5848b05163200a460780cf01b22ba43178cf3189e2bb45618fbb06de0dcc57c8af1233a51b41904c4f8c9a00d63e78034981f00a405883d706820d146278ae9042a2bb43c684791b1e2bc46078af8989f00a41c089bd15da310e23c8af0981b01cc5644691810601fc348455d91e623d44938c2d0aba159c32185de970f01cc58b8073181a2dc407f865b10b61e4c5fa840f08ca2e1c617862f0c6218a4b4e8fa0985f01cc42d8bf5081e2cfc06c83750a49303603980ff17d311e40144bd9951e08722d3c5a70d321bb2497c69d125d161e26c85830b0e18fa5acc10506da09345ac821c96f332bcab6836696b3188c1d64b23969601ac5bc42ff804a0bfa552c2d7032a0212550c8050f720a8c9f34a1f8c62034a50bc765230e093a11ecb8b047a4142297c8850a5e221a502cb99167a16745b78bbb110e03b43078a51003a25cc5e48ddf09d92376a2987f9082648f2465c6ab145d227e87e95788ef729bcaf247339a322f145b58d15176d14be5918c9a81a73b4c30584ab0dda034c2f542ab842a0df41ef8a9281ff2d6410a80ff05562e6c1be885b17ea0f7c56b8a9285570aac297909f162d14be5ac821501fe2f5c59f838110b6391c5fa42ab8a5e0aaa366c7851a3d14be29780ff0d9a2c5c4628bbd175a2f5c42d8bf52056271c6aa84a717c200a455246cd973603fc1e6c85b17ea2b5c1ef83cd0e322eb2297cb591b2e03fc42d8ad717ae2eb430b852f17c21c8c75f452f96b2365c07f885b15ae5a745fa8bd7175a185c1558b2115422b943888b710fb21f6c1b986cc8a4b05a41eb81a4855703fc5eb8bad167e1bac5ac41398ef6353c88c40ff981a2fbc42d8bf5118604e45d68b590a4a14bc3c28d97042a1ccc07f8c79140a25b47e587111b1e2dc46eb8b9a81ff421c63b90950e4a0aac5f480ff0ffe347c8068d4d0c0215449e092fe8e672d646068bef11861494297878510e60dbc09c885b17ea2eb45908aa115ca51dc1558ca11b1e035406d8b9b07be437470d452f97c204e45ac969d042a2372292c1390c5e0aaa291c103189513060f18fe2827304e44618bef11724e6209cc1390f222c5a09cc52317c218ac09c8d8f06421302291cb170a2f1e2c31581310b92427c18f80590a2e138c2978d9d2925130659f805916e22d6442d943d1c2a1314b5141999b1e0e5c0f48491091a0ffc16a808503320654390919d0a462b9a235c8c700d90bfe3dc87bd0b32154211ec6ab171904e609c85c30b4618ac098809910b608f417f80652d72103ca1e846b10b613045f68b95178a2edc1ef86670a29130642d84c10f9e3db228ac6ab0a91130626087cf1a6e2e62260c837143e32ac44293490d56383a235c7df293636643b143cf919620da17fc85b005241bc06c870705fe2fb45ab8aef1eda0c5441b916514410bfe1ef87cf16a62f1410a9437057908f6098809910b618ac439839100761ccc098862b10e60e4404c885b0272170c17f840f047a39949f885bd151e08740f08a17037e07340e195890fc204fc28a8e0c847b0264098862b10e60e4417f840f10b604e42de85c3047a0f3c123821d03c2285c3488197031a0f040e0813f0a2a1da41038e0c85ff216cb5c423d877e338422882ff0ec9079e1df817d887a10ec10e41398c5621cc11e81390e3e11ac2604139847a18ac43981310132149402c81390e424d6c0be885b03ce103c0b482912879079e2388e65079d05f642d8131013218ac439836f28be079c35d86c1277e50f40be926683cf079c0148e650d2216240c690050439149631584c18a5e14b425184c0847b18ac4398131013208f4297852500b24d6c09c803b0e421c7c343867d0b36150c1e787338f9e517a1e7c099026218ac032943d0dbe0a442c48168847b02043158873026215d42b693d50e2e414c09c81e11f62087442d921c82631e4446185c9047a0f3c3158791118621cc2e4813109fa1c5c09c81e11f6217ee399821c8263) (ReplayFast.packedGroup 6 0x91c5768b1904c20e64574836f02ee2be41ef85a9132e259c1854261884a2c240bb8af9015e2c640148b0504ca098457e4265963202bc0148b05084a2c2432e826502ee2be405880b510b62c741ef8dbd0cd6291c59089f711562d44954442584ca2c6445c88c308c909960bb8af9163202bc1238aed1e122bf40148b0504c22c2431088730f2614fa130c4b7010e0224030808b00be018c05790370ee6091c05a865d0c2e21ac76041779632091c57685e7163a05dc3108a3a82ef179c58e824715da2c643e78b150f2600544628fab0c4a016c10140af848e2bb458c8c4302ee2be40578b010bce2c744f5824715da2c643c68261160a103c57a840907ae106c5278c3d11d62ba46c78b0884c302bc580817715f2179c58e89eb048e2bb458c878d016202d433386ab159e2ba46c78b090c164a946a089f30fbe35d478d8a2682ef27ac0578b010bce2c7458c80b108220dc46988995132605dc6558af522a20992057c9eb1632091c57682611612188423c8af10bce2c7444080b1015e196c3338b051a9a103c071842519a62be41dec3710c9102be58c824715da1e341308b0908f22bc42f38b1d077a210457480af15f90ef658c824715da04ae3268c56815f02bc05880d906ea186c09596da84c327ac2f38b1d11022c64370866f077a0984314862513e62ba457e89cb2db50ef62f38b1d1632091c57683bd15f228ee00a8c56877b27ac2f38b1d048e2bb458c80b108f22bc4208837107be19bc1de49eb963217e45908b19048e2bb43c68c57133322ac4bdc80716f90f860f08720831f22c40c78ec5101a0f82487c331072649fa04fc09f010921be4648f628d7b1a5c3508dda8cd702c405a869b0cc2392443b42479632091c2fc43cf8fca0f3a2d4c3df121d091e62b808701120184045805f00c6091c81b8259015e02c43358af9005208543ba8b050cce1af457e909f15d20e0406c85a91d3e25243048cf321ce212c1c58af08d7b021c04480610116017c0318247206e1c8c3ba821504b213ec25b807d18f23afc5738ae91406185c1cb8cc11612177c067919c8cd7021c04480610116017c0318247206e09641be83df121e265c4a587750b51091e58c82470bf3216c58e424780c2022c031808900be021c12385f884cb103c58242618c122c24590952d2b561a844568b00848f179c58e8c5704ca223c2f38b1d0cd6096468f82470446081c127826110de2be41ef86bc90df179c58e866b1a3e088c1308949181e2bd421493931632103c1c588c51ac61c667a880208d7b25344cc837d121d099644782d10cd6347c7e6866b0bce2c741e48d1f044609844a48a411632103c15e8b0484c3085405980af04c209941be83810f022be458c8ae9213e2bf22f3c85b16310bc63ff87b90f6e213c42685e705e216342b58333043a330c042887f031a31545b9466b96321e1429fc85b08cb119458a44a7821a4e12232c7cf16390f363b6938506d108ae8f8831684432f245138bba81ff078c387916d2875019e07f806710b62fd4315822b217103fe07f82212d3a019c42d8bf527322fbc326822b0a7e2cfc389862116e20dd45cd8bbd07be433a110c06704422ef43108b170457019c07f88c30d7908860148bcb17c21c8c5d687732d3a019c07f860d099e2c5c42d864d0f262fd459f805b0cce088486a8cbd138e082c63d8a3b0511088607f8399071e2cfc8b08b70843f16bc76087d321d903e67dc80d280cf2c5c10f8bd701fe216c00a8ad700ce087c07f879310b62b5c00a8b9b17ea36f452282210e322eb44cf826d01f1088652389f7148a272c10f80ff0f2611945e5885b17ea2f5c5de9401254a12ac2d189d72055087e10f885b15ae2fd43188b3f0c4a18245eb8abf138e08ac07f847916e208846178fb8845759bc5f0421f843e18a45de80ff079a2eb458b885b118a08ac5fa8ad71f7223c42538be0843f216c02d83cd17ea03fc85c8203872a2314198879313d60a34101821e879b0f345cd45698c3e307a048c86f012111de3e7840917d6290420484771f822f4a23bc40907ae11dc59d8cf320e111de2048b3b0ad211dc5aa897b16da0dd4335497b91920e1c4bd466b88122cec6798dba8ad3102459d856916aa1e246748bdc8ad333ccabd447791921704561840915ba15e40538091005e303c52083d710ee15a41648b41178e19ac7fc847717ca45b410a885306622d525a0c2711ebe00da561c5c11192102467983d7167641c48878b54952317042cf884c951b04f40a0862d15cd25ee1988d530922078c022821d00b634224adc8c91875240e08580cc85cf45b43dc4091806e1e8c67983d7068a29041eb8877030215a40168c0f13021f6c64b88e3120624b44ad82e70cce2904752898101aa277c0aa81a92bb234cc048909090df1cec4ef4833916a367c45a843727ae205c10e45f794820f5c43b807308123e7a281cadd1532302215ac84d109e1d943b185c10b920ad4281824e886f226444b8437231505ae458816a88ef102454c8add181e2604aec8d33052e053443743d38f9e0f4a204c477081229041eb85f7057a2f2a35ec7930d7a21ca2fbc477148221d404c8a8c88ef102467983d700e603fc014878d08ca42e403980ff0192051c3c68b870a7e1ffc8328b7108ee2c6c9c78b3f10662a44318854f0bed11c623881cc87a7)) (q (ReplayFast.packedGroup 6 0x11e402f86cf10b6103c0b484ef072a27b49758653047e196c98682890fbe082c0bb83d7025636cc5934177a9c2331c4f0412b9cba0f5c5228967034502c60f180b081671c4c101405f80be078c36280b18c42231c922405f90b602e405987ed14de28dc05789c713a232cc610896d13e22b6c06c80b1277a0dd458d884b00be1d2c77782c703a62baa059c85b14de28dc05789c7196632ac4f88adb110a02c606c8c1921fa017a057ca6f1386349a045c48305160a3411f933881131e34136805d10b6018423c8067028e31cc83287690ec6088c3ef8813043a390c3f186090c4217440448a6f0172022c05780b30c0e1a546a289c3216102be2c494870781022e0b480af07ae53845b7808b167902be05880af01c628fc3038cab19dd02e60c28bd081670f24537868b27c64d3c3da8577095617644e88cb3139625b44f88a4515b621dc58d8b6e816329bc0b480af148a291c4b989f706b62c9c5af8b6518324112057cdc513a653845b7808b86ea2492044ccd10d9e27b466692ea80bb216c0308479028e1e3404490650ec62a54409821d0116390c3108629017201743678d431565022e3c680890ed2088c23c806110b6419454a8067015e02cc05886311e4e015c2969299119a1c34381924e8113216c030847900ce1e34262808904fe022c0578d1f044604ac2078177034b16740134177828605dc5958b8b171a3174567417784fe0f7c58589ab12e1050e5b08b2716c6036430786ab1bd102be13f8067152a02bc3ef8765044604ac20780b0825705a4669812b17322dbc59e8269177504ae025840912e2380c7778b5d14e2343459340af952a1f3c502408b8112051c3c684ef09e209b410e805b01160174362862118964bac0da823f248a218c9b8405d88f2018442d8a950f1a09b402d827f028e02e420780af24c254d411f8aa900ba2a4c19b905481731f3c69440afa5d609fc207950b24c254d4066805d019e0692045c147043a11e442d80610f1a1ffc68f823f25d6312c045840f0d9e224ca85844b27ca02e4349408b90b64bac62587ff04da09fc5378d290116180443092e10f6d022e42d92c7037e033406787e10a490226262847900c2051c3c68399011202bc3b28223047e022c326812b26fa18a424c81030c0206e40a282750f6e409c989412b90b6019c80a847f02562e2c5c48b8f096e1a8433788ec825702d44b889d51616058c2b840b5948210246de8169081e29ca045c85b00ce2a5404580b390b602c4207816919a61f3c0258a9d15c22e645b78bab17760f2c1b8860d246a2a1c60d8e210a0224441868e5681631f3c5e48b9916de2eec1b88e868117022c9be40af898a216c03387df0ffe204c54a821d011613cc0578a51149e35d44c080b1081e05a4669840908fe2434a698149199902c63e7822121f22eea057c52f081e2b4a045c85b0c52040c4398c4b119902261cc878d00ae138c27380890ffe1d843a4408980ae0e64318878d028e1a3cb338f2710b601843b2823f25be3c640a181e10fc223343db83fd0f72275c54b9228810f40545378bbb1ae232d44764061810e045c3c688110732022c68c80af028e2e94044809900e601843e78bab17762f545e483bb203101865bd8060811722ac5be40878f1a2044057814711ce1d9404482230ec6131404c80730166021c5dd8bd5179202c45b74087816602643c68811174a239c3b184c50eca088c0a3808900e6021c5c68bbf175e2b7c5b181d701160ef434a84032791021e05980990f1a20445d288e7028e0224043816316ba2d945b0866103ae184c37889f113b618fc2988166810f02cc3c68811028e2e943b2808904461d8c2628099010e2e3c0588b8a810f02cc04c807306f202d4043878d028e20443b2808901322ec405980ed0ec6131411185f1236e277205ac0b301321e344088ba50ec61d940a3823f0112198459b93f7016a31f434a93c90fde2edc5838b9d0d1e110c77c40b58cc248144f840b381321e344088ba50ec613140a38089015e01cc5958b2f16662cc459e869727ee0b02058c697011502be3b18b6911a9022e3098f328113204477888d910c20922043c78d10222e945c781470c12216c5ea837107be29bc3a68a9318c2082c1cc88731156018480a80639de24f0a030c0570bd1017e5df8bd5041a271c4e8893d12da1cec4254055809600ac84d805480972c64057804b00522c12025c12b0bce2c740bb8b01016202d402f8b090d7a198402586f280bf04ac2f38b1d010e0224030808b00be018c057903702ee2c0458c809916421aac05986090c562bf433384cf01b2359a059c5e7163a199c58c8099164207c458c824715da1dbc3c980b283e32c642f38b1d048e2bb40f88af1071e21cc4618c5683e304ac0bb8b01163202645678b208257179c58e8b19048e2bb457481f102562c220f8c17716022c640578ae900522c140f88b210d56179c58e8667010e0224030808b00be018c81b824715da02c405a860b254a13dc4f98afd139635d43cb863100ae37f444585ea83e32ba42f38b1d163202bc0148b050cce091c5768399010e0224030808b00be018c81b8177160202c405a809916121af430592a509ee27cc57e8eb71aea22bc45581f081672c540bb8b01010e0224030808b00be018c0579037016602d41e741f192ca07c20bbcb190bf2) (q (ReplayFast.packedGroup 6 0x1146be8433074104ae32d8ed7010a2f4c0c6869b02262db4964840308360f045c141139efa03bc59d40b180be216c5ee88bf011602245ba8bf310fe196c39185310162417498981131dae2f4c34d863f133e278a089c8bf10b6017c045808910fe0cbc50980ff0b9250ec247916d080607143f184331afa529a058c8bf00be022c044887f18661a149168aa10172191c197821d1b16048c6c6800c80bf22fc02f87ff0f6e02c443f856f02263d7c619867f0b9620b2089c7ff0f6e22fc058887f0ade216c02f8b4316aa1ee45d493130eda01f410382f91676093c7be91110a961634aed882d26be3f32058c05f0ffe1edc5a18ae710b62d543dc8ba9117e0fbc66183f507ee3f342a285410ad6214c3b6832908fa120403e84f30566087459d8af3020604f2045c85b117e2ea404580b110fd02e645f885b04e2442c61940b18cb62ea45ee8773096e1c8c49e914f13f61824839860d0c2e1d145dc8bd3042a2dfc3438689206a2d52045c85b096e2f7439180b101160cc449e8b5513f638ea058c85b198602e425b8bdd0e46171c5e98c8b0c2e453a045c04b10b60fbc5c18cc3017241742ab83c917ba1dcc25b87230f462a6456e8b751cd62fcc3ef89df127a216450489fb130a2ddc3a787510e8a13240fa82171fea3b6c3d783b08113330c42d85c500be2f740448b550f2a453202fc7ff00bd022642d8b7517e6022410a87752c42085404484fb10b6330c1f7855707921e8c0458bb9127a258c19f80b1156d02e63418ae28163330c2e2885b079241c41a28b3b019e189c91587aa8117012c42d8b830eea08543a38a99105621d42f1899f001a24f44ef898320ba258c4ea8a090d56022c87b9071068a514cb0a90390baa035415f85ef075e06b40d0408b809608b4355877506e608544d089df127a33044d189a5129225c44b183511176098c701833f0686014c162817f0bae157202fc8bf00bd022645f885b1b6a1c8c3928bdd17ca017e3c38ef705e100d686b80f11621000e03081470f1a216c23c805d000600d46f3868f00be02c443080890fbe1d8c3b284e3047e022c09580e10226366404180b88227103ca8580cd02261e6c32985470d2504ae02e80350f1a051c34780b110c2018442d84790006017c04487df0ec6138c3b2823f011601fc05c408b83be4b7c5ff40899bce019c045840f011237646a18e3f13ad022e6f3839500ce1e347dc8885149e02fc02b81df2cce022c82780cf1e4a1dec1e0852b012205a205fca6f27ee4612058c85b00ba00d46f3806100be11e400180670f1a3c9c05887630fbe02242078fb914de143c4428a5113961f3cb52408982d202245288a4f12e6102451a40b18f1a01741ca8873006a3c9c42d8de700c211e400180670a3202fc3ef876101f60a2410582050f7a14c4058840f02d205dc0448477149d02c69fb8fb914de2214527877b13b602c205fc05d0f1a0e545bd828d065602e63c68765047e00d427184c5000601746f393f710b601840a3868f014e11e403387b70f7214c482f8fcd081e05847dc8a6f07820f2418988770286291451f8c49139626744e780b18c7e2b5202fc03500ba0e543c687ff21ce231483283310a22215201ac05d0f1a00d43ff84de806b1e3402e8395006a231c6c7805b00c211e4001885b00ce051c02f80b101665384013405f80be01741ca80030f1a00d46c788c710e61824030847910b6019c20780b316de2eec65a8b3d1c0a435202fc00300c211e442d806700be103c03a80b38f9e1cca03acf8f1775017e34a805d072a000c3c680351b1e016c463806108f2216c033814702d202c402f881300f21eda02fc21d03c601d43ef805f0ec501d603a83ff091a100c01383d722a501d62e6871d0cb639942468403004e0f5c03a40b1856e08fc0588813043a078c373832b09264ce414640b18ec63da402fc51f0f6d00d6001885b00c223a43c6806100ce11e402e84550006017c3ef8763098a216c80a803513aa06242f59348806b216c030806708f2000c3c6805d08aa017c3ef8763098a02c44448cb3006a05a420494e0806b103c0438035015d02c6001901500c211e442d806714a2293c6ba8571016205a42078a6f230902c6204841b177633ec5ea405f8096216c80a805f081e05a40448a51149e272c6ba840929c22a745708b6f17762f549ed9409192e33ec2f78c37093a03c446988e517d9022660b81631109017e80a8fb914de22145288a4f14aa272c6ba8a4113ee02bc2ec85db1c8a045c01d80311822036c43b83e504fa4d22001c05d072a216c0308067028e1e34136805f1f56363c31488c50172396c42184c509de13c4537821d0206077c300814502821a540e680cf000602241e4858902d2410c1eb8bab03a62212044cd450bbe152465a40038096033c0ce8a6f0f461f7c3f687eb0eca08fc13a80bf01ba211c3dc83c905a202142ab808910ee291451f872f139626742ef8c110c2e2e7c560863f000612cc4df853a8113012c54e8ae117aa2eac65a8c070c2e24448a7405f8f1a09b402e847910b60184033814700b6022426284ef09e20874059805f081e1b3c058812b03e21f7c3b2823f2a16196432980cd0a8e329a0f8c0b910b605a40c28b6f17aa2eac60b81d3996239f20c2c7cf017104ae030805d0f1a09b402d80b3011213c40a3821d00ce) (ReplayFast.packedGroup 6 0x11de0038df488cb012c00385b48897001c0258ff4884b001c8b743cf800e012c8e743bd8096001c8ec42c38096001c16143a9800e012c95d43a180964cd20bdc00702f50d5e003804b14f5084e025800704250cde025905a8627001c48842f18096001c81d42c78096001c7fc42c5800e012c7a542bf800e426215bc00707510a3600388e084fb001c46f4275800e235a138c04b000e405a134c00711b5099600388d284c3001c0258c068493001c025890a848f012c00389068437001c0258900812f001c0258096840b012c4714071809601c20fac04b11fd07c60258c2c83a7012c47d41cd809640ba0d6c04b18c506360258c0a83132e3c3f48b8a82ff193484f813082ef012c0038a8116922e2c5dd825b16c1055e5a78acb17bd051e0f088c30c5e0514439883b03861c7a0a1c7c5158e32d43a2413d90a63aec199412b97ba1c8c091c12317b9049e40089b7193e2272091cb83172e2d548478b6c823b2fcc5c18bdd1cda2db2089c78f0b4103fe0ef8103028100f64599263007903f600382ef1dca281a05ac3af076a05d488d408d88563ca2021c8b50d861c6a020c6c10d8a087201fd20b0696454201ecd870439001e0038adc80173df47cb936c80131e3c27486271cb5001e01f804300122b1401e8d55000e2b3430580fe800f0024562809915ca001c568800b15821e2c01e8d551842010401f8043135a17d430786ab155a2b246c7840f157a2ae45858ab508f2144c148403d800e2b440058ac10f160024562803d007e246c05a8abd011a379c3158d8f15620c845568c8701b2183c093408d816a2af44e3800715a2002c5608acd011a01cc4578ac9222e2ab41cb90ea811b2b3442d804b138e0024562860b186e2b9435080b513de28fc0468a5915c219bc6fe8abf150621dc378855f01f902d60048ac5008200fc0898ab5023a2b341b8835712ee268c305803f008617cc74486a1016904760898ab50012026442d8ae515c2258c51f8041161636f41b883df12ee0d044d185d31359044e22a800715a2002c560811310b611e457081310b01044e5668947138e0024562800715a2010401e847910b62ac457093d90e7a37f2005c009158a00f4021860d00162ab425b8113159a04ac4ec89b30a121e043be8ab10c9a2b62089c4b700122b14306803f0086216c5708dfd138e355407fc5ed0d6e051c05acc0d15c9002e005836f09f6045c02d8009000e2b441bf838106ea2af45588ab50f1a091415b400b80122b14306803d007e12dc06c821a8013001c568800910b6000c3b38ae080132ac40038ad11c822b04004807d155900260038ad1001239045608041007a00fc3888629156a02745588373001502763c68f3680171e0410a809c8013216c4308ae1000e2b4401f813d15b222ac4628ae5157a002c5648009156211e40648ab51126196c7534009800e2b443c280090f0201945604009918a2af40048041007a4f6405a894880170024566800715a2010401e803f0cc21a6c6de8c27148a291c55a894b13ee1c4423c8aad00b22ac47c893d90b461e047188ac08013230c45c800a800f2b740048007158a03fc39187730eea2b0455893411e4e1894779827f216a3bba07fc72315ba00240038ac5008200f4afc8a09142227f408e8113156203fc89a93d907022af47d58aac822757e45088979141e26d456e8009000e2b1401e804302263c2456084b70a12216c3048ae110e61f3c3c98ad882270dbc1c78eee811f225c44c943f1de1004e36090fe80132b74091800915ca1c8c0038ac510b623144618ae1157a2b344308a0b16262ab436d8ab480171604570400991562b64451813c800f00fc02181431592001c5728add028e02642fa8acd13aa290400488a3115e2b8455e86611b7900260a18ac9007e010c56e81470bea2754659800715ca026456681570ee61dd45608ab110b63c9c5708abf1559001e56e80430082050c564803f0d5617d44ec8a0d1a7227544ed8a41011e002c004800714b2044c566885b15c2198431f864110ee1f6c3ec81750025044e021804102862b2401f86ab0bea276450681130e461d62089c1570226178c3a387df0fca2b6446187730eea2b04558862b0b92193477988730c2221520abc1431592010401f804315ba051c2fa89d9141a35a20a3c6ab0d2e019c04c8acc8287173c56e413d8f9e2b82089c04100861dbc56e8d69141e268c0898ad90f2204ac560411382262b72095c5e30c1a26b207fc0ff02472b64089c7cf10b62b8207fc7230ede1e443c98ac11562085463c40b98bd602c653b89d481174454227830324a1022622183c1077e017c782816102ae1edc2c4889b114e228c40087df055202140dd93c900e602940538beb178e2f745e9887917f21c8c04484a309763ecc5d48e4f177102265e98577095217446c684c517722fdc700405f85620aa40b081570a8a0212006c85b117e017c5ee808b0e46022443f8b750cb62fcc0068a430ade1a1c2ba905d0f6e1ef45e987df100645b434d80b1056258441e0814902c2190425484e113c613145dc8bf71aea1ab2058cb832592044ca71400d917e017c045808910fe02c43db87bd22da03fc61980b9024641d4006879b1b1903fe45f885b00be022c04480b10f6e45b43ef87bd17ba2dd45f9887f0e464174095832f142641d407f8493091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efc42d8bc900ce03e43e78bc51186132c04685430d7a100438c804f010a0aa484687b905fe008440291c2809f216c5e48067028e2e3435e80f91696096c5df87cf178a230c04684cb08021c645e088dd0fb21f6c0988b9f06fa0854542816f031607c4ac4912104a20d941c88b31009e1bbc4cb81cb04c2133425b861b0271100616a8e790802062c890414790b62f2436e808d269e096c5df88c708aa0f2435e885b1792019c07c8b4b105611b423f847d028e40347cc878517821d2c1948251268a2d8a3a5c21506e60cfc67987db05c1051e07c801915ce2e7c5a5916d028e12f603e8b3088ff171c2eb88c701f22d2c10a943b0e32215c8b6879103c6397c2488397180111b6216842b08da45b4260408d80ce216c5e4874b09961af425e808d08fd12f6033885b17921d2c265825b177e12f446186bd22da1ffc21681e31782123c183874c88ff03e425e806710b62f243a584cb04b62efc46184c1060e1d345e0878508fe0ad23a6c0f916961d2c5b1837304b62efc25e85d7042a1c8c116826313be2522260d43b0b82171c260821c8e97096c5df84bd118603e435e870d0e9610f421d916d043a1704981813c8e97230c78283bf07820aa415788910e3209441b681bb22da341410e47198f0a3fda386c38b1ac610a438c93928d7b216c66746778f8a2f222ebc0f916961e043ba8b9f0a2e2f02265cb8d01f22d2c5428b631936132a2e6c7eb04c1152e123853e84b7417412d43f98e82280212dcbc90dba152c5d7860b0dc23ee45e48a6f00ce0fe45b180f916962a1412d9147171a2cc42ae909f1d8e37f22a5c6e107f22f24537806716c603e45a58a85042a0dcc12d8a93171a0f94517882b08fe2f04391851393be0b8223fc8c501f239043c28fab23dd0fe637080f916960fe442d8bc914de1b6c59886eb0e1a2e7c1c5862521ce1b721fcc067175e182c37080f910b62f24537806d02d20fe41c58d6301c6266c35b43f981f22d2c1558b8c84bb272c6ba85d681f341745e486dd07f22f043c680f914de02640338bc90c9a2cc423f88ad0c562ebc02d825d0e262d8c92f8b8c88ff0fe45e080f914de193404c8067179211e400a8b630d7a2e321fcc0f914de02640338bc9150a1f3c5e287931186193459880d908fe2ebc456801510e62e341c783f888ff03e45378bc90f9e2f14461864d0e8e178c23f8b9f1bce1d5223fc0f914de02640338bc90f9e2f143268b310c1e19dc54284fb096e1c4c86a90d90fb62e344e5837f08fd12f63a68bc487f3144c5b140f987f22cc407c905d179212f431490b70db912f682e8bc90e962efc2a5806707f22cc407c8f27173e12dc30b8baf0bb2271c4e58d55148a1f3c72e8bc5199e12f403086950b99152e1fc8b3101f23c9c5cf84b70e962efc30b905d17922a1451790b70c522ebc2ec854b138e15743a9ccab1af503e682e8bc90e962efc1fc8b310e9a2f143c988c511562e343a98bc11b7a291452389cb1aea27dc3b08b9f0c62002407c4761a0ba2f243a68bc5118a2e346de8a4513961d2c7608bbe8ea71d345e288c5171a41745e4874b177e1d4c5cf8617096e583c6de47538e9a2f1445580670e4641744628b8d0f262f243a58bbf07f22cc43188dbd148a291c4e58d7513ee1d4c07cc0f9175d1d4e5c68e1116262d8a3a6d05d1c1d1d2e42d83f916621934517474980c200da399d323110d1cbe3fc888687f3216c5e4870d07f20f241eb8169072a2f2401b87cf178a1e4c19888c51dee122c216916c87f3216c5e4870d01b20fe41ba8b6310ee29144e591e11d422ebc5cf93411bce22bc462818487f3216c1fc8bc88e1b03645c6870386fe0f7c8e346e78842441235eca8515aa144a25ec169097a1f5c44b46ad887e22642cf80eb2202070c0df91b88c931d6c6b986488497226412587b68c9326dc44b864911351a4e05480a50db11a3e7518a652d1a1a2e2cb8166846b09244a182348363330c0d8468999864fea33dd1ad043919ce05380a509ea009412b46498c92205c222466b845a313469584031872019a309c6130a751926a8a844e8c8f05e41d8410982122eda23ac6d9043a11d444d46139376098211fc23f22ed0d861b080cc888b1114757461198ee3e5c966821c8bf3073c24e45f58bfe13c492240a1a93602845f245b586d20d9c11185b48be31f343e581d28bd32f4c5dc95550d2e01cc5e345e7956e2d522ebc9f701a503f64f980fc8b9f15143db45cd978236fc5cf427d84fa24b2231c3dd08c5172e3918bb28b6b100c99245a984ca074a2d0c24703a51606ad484508a07232c9d0404b8096140a003c007009630522b8c00700961fea094c007009604a229ac04b000e14d2171c04b000e0b8a170c00705c115be003804b1319132e02580070995157e02580071089096e003804b04b5157600387528a97012c3394179809605e229fc04b11c914be003804b14fd14b6003804b1c59149602580070ff9003e003804b001d1466003804b2295144e003804b13711446025800718511426025952689ef001c02588fc830f001c0c343778096001c1bb44f38096001c44a44e1800e012c82541a18096068226fc00700965522117c04b045d12ee0258f2a8947012c81c421180960842065c04b000e032a24ec0070096398224cc00700963b52241c04b0cf511fe003804b2c35) (ReplayFast.packedGroup 6 0x18bc084862928122eec5d5822916ae1e04537808711e213145ef82ff0f0a56448328506851b2eac5b7822916ae3f1459e422997560424114805b05860a34694820305ff0bfc5f6428d85160a32161c28d045202743048cb50c420b0c1458bc885872cf45b78bbb01da04245fa920b13aa32cca8d428d84522cf404e8609196a12f2114c09d175604243178629177650241148bdf005234b2114c09d0c5e182465a800301922b1c537914e813b04245fa8b6f196a2eac1bc82c304522d5c04e800317ce032400c87c117da00544618b99244a2f52114c2c302122fd45b78cb517562a743c08373042a11ac207801909da2e642ce922517aa141c1468bed062a14441148c690d621abc1ed83dd04c21f440f8428d91861e1468f82230519141e5f38ac7226e050a146c21506e604245fa8d2b12e225d44ef894d158e0a3413144ed85860de41cb84ed118a1e1443944ed821211ac2078b6f06f22eac12c8ae7042a0dcc1618bed09da088c17f8397233a07a406781450686038c78b44ed97da04245d582ff118e0e5c10a825915ce2eac0848bf5233a07a4067814519420d0c3068963177632ac54d85f488d70964161837902122fd45b7816909da2e641cb816908d63ba443944ed842a0dcc5d5810917ea0f2c7dd8e1b1ea6258c56389971842348c7018bed04461b3210dc21b03b50bfe5ea8a6f183a0bfa161cb6f196a04245fa8bdf09da2d5c116872306e6491c16144ed975613b43068bbb0c2e2f540848bdf0e460de45fa83990c9a2fb4577899f13be29445048d8914ce231c0f484c524d217fc34a86c1111a0874201950289db0de42768b57021200a400c8bdf0e462fd465a8bab153a13344ef96cb127a2824537866513f6193451e8bed042e083c53384c902c513b60848bdf0e462fd45b78cb504b208b4a058373248d0de665a8b3d1756186c1bc84bd81b21332114c7ed045224921bccb6f167a2eac7e28b5705162eac5b78b3d01b212f45cc83790212167430d8bf5196a009c265c5dd1966335a25ecbab0c3632d426584bd01b2133400193f0899b2f7c3918a9e897b12f45d544cb802a12f67e28b5688ff0f3c0e9446d8afe11b223ec4250e8911b612395fe888f109429f410f97be2bbc391810e8437086c49b40718b6201c44e24443a0662ff434a84c52c6222121ddc2650a7d04965cc8109024a2fd217fcbd514de366c71342d38ad200a2092c40f2d5605a2084c12505a604240398099077618c453782ff00c22b1c0328bd500e635c45dd899f13be26844f989d51982034a17fc10905fe22ac1698feb1022111c21cc8110eca10063dc83d985f22a8a1ddcb3d05fe22bc5cc82d3021202645ea807304da29bc6b8915917750bfe1698b7d1022201c7f542d382121e2c0924109821204940e5c8ab03131e144bd410983122f7c5f68bab02121df404c8bd5167a18741dd807314de391465a89cd13661f048368be700c22d5a084cbed02122e64457818917be1f045f38cf914ca1a2cb3041898e8e0492084c12517da04245ab8061253904265d5809917aa185c0398a6f17da0eec00d82590f0604248c686ed17761a543888e45196a273474089b30f8246442838be70fbe131493893c90d464eea084c9f313963912002c0370d2a042467c8fb9000a103c0b4815d800601b2084c15d003604247dc88ab03121a5c602418982ba04249438fb882c7035406d85a882bb04240c4887500e62334033840f02d205740b181cb0f2600a420489711616088c68f80c882bb05740e5c0730679057623c800482131a5408483d9039635cc7dc84ed07b2072c08486951ae63ee40338189074a102c0ae87df295e1b44527428d860e1c620aec1090d2a0f640e58d731f72057401483a50cf1090e1468ee283972f3c0e58bb48213042460241cb8d421a5c0338073003505760ae810903961a54121815d02131f3c084415d8d2a057460282d31136225c221880d08e90b4e2078fb882bb1a541698fb902ba1e14abf42d3831205a41e888750d2a01cc00d82ff08020b4c66a96a7127a216431e8a3f130a0ec43e186490b4910063918bcc85ff1e1460242d38d2a35cca6d428b800603220e5cfb90f0a00a20ddc89b112e203485441b3869a35a20adc4390231051eaae850c827b0e4c515413984ae233c41240f9836606ec0a2404f85120b4c145401b9f9e1b7442d8ccf01f22d2c00d8b8d06fa085442d8bc9003222ac04c8bbf100235cc44c804f02d244ec21f859116c621346eb878512c62f04610866a809f0df4869401b90b62f2400c88ab1056115400d8b31009e2ebc09c8bc31bca298c4008169113217dc20190208273216c33b404f90b62f2400c8cff197d006e00c88ab0036427c5cf8019096e026442d8a6f01f22d2c10a804f177e2ebca2b872302b62f04046c7851749013e07c8f71178a00645a588ab0ede1dd44bd8bc0803303e412d8bbf00323dc42eb8bc48033013c03380f916962a1482e8bc900322e348f1821506fa157a00cc08d178a096c5df80f9169600645e087850a2e363c25e8b9e8033013c0b4808d20ba2f241eb80f91696085422a8bc504b62efc03387230e962d8c1c580192b9e2e7a046c82b009e019c07c8b22809f096c5df806701f2216c5e486bd011a051c26587cf178a230c027843d087645b410e85c10dc604f2027c14704b6)) (q (ReplayFast.packedGroup 6 0x29bc8a3405d9bce145a013c087003a1e445ef872300ba05fc2e4862b167a0364013801506420c7c5ab959116de131463f402780ba007404388c30c561e44439817f167a04240148bdf0e462fd45cc8131071e2dbc2ce827b004e277c1e58971170a492c07183390c02312c34a821d2592483432a405d817214ac5dd802902122f546cd8a6f00322f7c3918087003a1e445fa810f213e2e648a080b100ba2dbc7d689290722342a087cbd501de2cf205cc02902122f546cd8a6f17be1c8c00e808717ea1894087801517323a748a080b91679043e014810917aa366c5378bdf0e4600740438bf5285a267c077900714a22cf45f38889213e16741c88a4a81731b6c5b7401d810e042400e80b917aa39045ef8029201e311a05cc087003a18945f6810917ea0b4c00c80b904b2379c5cc810f069211e41c78bdf149a2cf406c837f0ee21c8c4ef893d1412293c4b187f71aca37b45948a6b0469043e043801d0172379c084810f1c822f7a087c7231fae362205cc109003a2fb45ab8f6d01722dbc0878bdf15de1c8c711410f9c82021a05cc01d010e39041a4808702122fb47b68b57003a0b4c00c86e109f62fd45ef8aef05221c8c4ef87231412288452787f728a6221444386b10ade091c18a89c11f6d007600e840f0212520403ac28b0051017652a89f714a2021c12e86f10c62272459e401d82122fd45dd8bed010e006403a805d003a1e5c6f38bd514de14ac3388bdf08f22dbc058822106a2131459e8f110c62097444240b193aa35d46598a510a5a176a00ec05d02122fd403a801917762fb45ab8f6d03322cf430780d9070200745ef8aef01722dbc1c585b501c602c490540b9870203b4087401d810e04240cc8b3d01b22d5c5dd860f17ea01d41c080b9098a01743c58f111776183c0848bf500ea00640438885003a1dec076862b06422dba0ccc087021201745fa807500322eec1cb863103320cf41a7878b1b1e2f545378a1904ba308c44487df29363c442018f99230e139c5bc824e84bb294412e8a54869f2fb40848bf50d3e2f7a19ec19900ba04245f68bf500ea0cf48788bde867b04245fa8bbb010e1e2c6c7852b0ed21d9426287df1ced066602e8397010e042400c8bf517762fb41118199118e52045ea852b268a19c45b78bdf0f161da43b284c50fbe33ec1a7801c8333088c043805d072e04245ab8bf500ea43ac5ef8aef0e4608b45b7836508064b2202ec10917ea01d400c8bbb17da021c5cc833d14a2293c0cc89ff1c3a18243078b3d00ba2f7c34f8a67044613141bc8b572b22129688c85d522c90de63cb805707320a2402784a5253101760848bf500ea2e645dd833d14a206643078b3d12960de423c805d08d72dbc563914086f3021c3c58b9902122fd45f68a9d16ae5644288837d16de44741c8822318050cf65cc810900322fd40438d7914da308c4448b6f170a1f7c577949b08064e443c58f11259a138c6cc8cdf05ff150c161c161078106665cc8bbb17da04245fa8a5114a635d4740822103321fac26b857d17be3fac02e8b571eda406a0ccc109003229444e5828d17ea01d41148bed153a06643e981f08333042400c8a5113960a345fa807504522fb43e98198851b12e48814229949e276c52889cb0cd2176c0b986408333269c5dd810900322fd45288d752416038c1108b9900ea2a740e98229167a06645b780f1084a4502114c1d301ce10944cf419993fe04245f6808709f60e440cc8bdf09b611e425987272b223db43a2419997da2fd4b5a87710b69050e59482ef04c102762ec89c7195635544ce8b2905de482c32080c50341021e043819907220a34573959105860274314810520462ff481983692cce4b1204ec143013a32d45d5810917ea2eec03a860d045229bc47888ed17be131464042299756183404381990722042404e8019196a2fd431788c3045221cc3c28a3c85872eac5ab878115ce021c0cc83910212027400c8cb517ea2a745f682ff0c5e0b0c3888bbb0c1a08a43e88745095e1f4c3948163194217741be89c7173235540f495b3241508a64fd822914050b0e0cc81091756027400c82ff0c5e2d5c3c0808707222fd45ef8aef0e463b2c161428d810e06641c88109013a00645d58bf508f22f7c3918773051a2bbc17f8ecb0c5e0b0e5268bba851b066404e8087175604243268bd514de366c47886db177506660438cb517562cf430d8e9701b211e4266414383323a5c5638109013a00645d5819916ae1e040a18bdf17ea19547658bbb1702021a0a1c199010e3a5c0a187111775050e5d5860d010e0e440cc8b570f022b9c5638be70212027400c8cb517ea564475f814314de27ec501862f04533554660920b19d617720ccc08708f2021c1c78ac70212027400c8bab17ea2f7c32a87731d962eec0cc8629020a40cc34a85b483332eac5ef877302122fd432a8087071e32d459e805b0c3603642ee93f1138e27343c98c7b18a63a447198a3c813b021c5d58be916ae56443c085070212021c5f48b572b22103c0b4802917ea02745cc94d906fa0f2c7a98983132e0ebc691828f111e2fb204ec09d04522194014809d118e021c1c58be915ce103c74b81e91efa06640a293851ed2354a114c08717d2363c74b409d8212021c5f4833c810f021c2078169013a0a343178229021201b2043c09d051a) (ReplayFast.packedGroup 6 0x9604680930036009400a80b9118a1e1401b80030ffe347c4268afb0af6093c10387ba81731d1c033869b0cde02e401b87a30f9e2c345b589c71e760ea205cca5113961f3c58640b782aa34841304025811a0054012825b0127103c0b4802902ba3b32012c02500ce19bc34d80930c2e3b044e38cb3139626744f88a450c821bc443b819f05962224177845914f205ea049cb5f1a362e22012c66f149e290443b8a5113963b041ef8b88802b0424046802500ce00a400d869b002a291451f8cab11124accac54015821202e40468015004a02dc3c880670052006c34d88750cde0af40498631017e09740bb40bf9056019c44480bf2b15024e08480b90125042601280290172023400a80b70f22019c00d869b118a427c03693f702d2042444288890fbe100c427832f0652055c15e83c9021d055e52289cb2566496a087c84d0b8a16fc0428c5b043904262758a4e8173023400a8025021219bc05c8b4f16ce2cd41bd8215197502e60468015004a04243918625011a005401280b71056019c014801b0d3613ec33780b908aa439c1b7810f14e25a0459387db138e32cc4e586190fb232ac4f88ee521260bbc23b410f8e4619bc4ef80ef0fb62c9410a82e0821302dc41580670052006c43a909f0193055c3918559017f1c8c1ef83e516ba2d141b982150a2502de014801b00ca21d4337906f0ac203bc39d82f6804b1e2c136878b002a019c00280251f02286405b888527221f7c50b40b7804a0324032c7cf007500963c5801500da05a405b8036802b00540018036802b005404680670212103c00d869b0f2e21d4337802508aa01949df93a10c162b3c2ae90df0c6202c48c289f101a5019600a808d00ce0424207801b0d361e5c43a8331118a427c42787df110a02fc5274025802a02340338109081e006c34d87970cde024c318839900ae00dc032802527220ac494c8a4f09f23a541e140659d9e4ce452d8580802b02340338109081e006c34d866f0c4a01940878a51149e272c52089db222e36f401b82bd0c7e0f242988e71030a00549598b90830b1e5c43a90df0e0e0e6402b80fb2b52095a087c0650c4a02340338109081e006c34d810f27220614033869b0c4a043c44287df11121e5c00a958b0e4602e41cc805716f63b3a05cc66f017203bc595410f8a36005483140658c4a1e5c0324109811a019c0b48409149e0424087869b04b63904014410f8c4a019c08780151f05043e0338e412aa5042604680671f8229144e58409149e27c44ea87970cde00147bc9681143e2d82064ca511aea1f3c7ff40b98cde36f42ca92788127019c046866f000a436c6de8a0b24f228fc3a98b2e811b0234602406180c210e2046c08d012618943c88065179a1c8c05c8b3301922d9413d893d07be258c5c7884b118a3bcc62840c9811a024c3c8862500ca00a405c8c61166629cc06488c50e062e3a065c26503a1032604680930f221894032802914e64d044398b4d07160aac5c740b98f2218940328bcd213e2e3c05c8b6507221b6c455887281730f7c3918a8901961f545eb8b4d115642da049c093179a00a4539872301722ec47ec8b328173024c5e68723005229cc046909f29e62e3a049c005176202343c880b9003629cc04993f9213e2e3c1ef899900ce447c2a4840308221f7c5b283911ef62de2049c08d0f22024c4cc8bd68127024c5c780b9003600145d883630191024e05c8a73003600145d8808d213e3184624820d16ca271c8c08d5500ce289c049920a817300145d8808d00e6103c03381690812275452780b9213e4fdc2f785eb0127038c2628092817329b45c74093a13e2ccc7038b6507163e541b384331f2d023605c8109072e536c60288c5011a00a4207878502d221cc8328fab081218242628bb1000a27542f5408d811a02e460288c5182204245d08a73012618a47d28fab002a2d943c28b4d06e62f34997821508ae1c8cb6585052545024e6028c1129b62e8480a8bb1000a024c3c2922f11d9023660294db01722e8467f8801011a024e0148bcd14e6024a084c0b9180a016c5998ba1040649ca05cca89171e04245998a3718c2043c0338125081e02e2092d2850035043e0398363003504263e78bd10212043c0398a7311562e8404981891799043e45581cb0c5242dc5c0825f02d21ec420489708213045c03381090c52043c36d8b64821f2e3c544841106e22c4c39d855e82132e3c80a8bb1000a03242078169081238da064c3df003629cc942911f09d6152406a84150822104c4ea90e30342482a05cc49902d1024e5d8800511e1021e32e8ce71d81009e51b8b2d16661974b65401990b6006200ecaaf168d00660848bf5010e007401380b9003205fc28b8e4108f201d40d2401981722e64084802717ea024c00c8479000611aa049c027010e042434a8da72811006604380c9167a18c405c810917ea2f545cc801d004e1d1c3c881251776024c5c2840f003229bc087412581922cf405c810917ea2e6400e8027010e419c388846a821f13ec30580b104ba308c1778cdd1af2438c00740c9817204245ea8b99024a29bc6cd8e9c8173042400e8027010e1e4484f8b3d1c8203645dd860f00ba502405c8b572b220e041a189631aaa24f42f5922f158d02e60438027003a3904084805d28122f545dd909f167a000c23c80c916de))) (q (q (ReplayFast.packedGroup 6 0x199c3e7803a818f000ca4d403b976e00ec59c8b9515fe478204dc40f0c5605fc2e488c300ba026c38b871f03d61a44af38193036e479204dc62b02fe230c3c888730136103c04c86df0b1206e42a18e6509f9026e2e480a703d63d949728fb080bb1e442e4805d214e0c7c2cd8704804f103c00d80050c56009c980808d214e024e36285fa811b00144618e4101320234315879110e60dbc0bf882b0cce13ec03386e1026209640498b9116ba29e4595872301b209ec49e89df07ca0f9c4e38963123625c42ef968b01d212e41ab81f100aa039449981dd0241024e3338dbd07be29145248a411396259c4778063002a2c9c7f280d91cfe03442ef8a5d06ae12cc065408d8c561e44461887326820e2c098402790ea0014207801b0cce18ac04c8067004e379c3838dbd14824c0403193bf075a026a031c41103f1009e002862b1c72103c00d866710ea009c38387cf05562d4a013c005081e21d4463803700424efc3e7802680430e2c214870d06ce0d941f680212b1244841284059871610a4386836706ca0fac1f68021078e0be472c402797b600ec59c91d716a50056018802d0bbd0016013808d00b2001433787cf25222e9a002c059000a009c00a808d25523bc43918f6f02d2525c01b4061933a190202cc02700c249b2013c0270009011e76292631de2011a013c015115600dc400808e800b1f3c0138061011a19bc01d8093000a172c5c5893d213e271c7608b9c800b024c013803b00b20184002801500e6006c046866f0c16018c3378ec1096e271c8a7899d1d6618fc4008e8480c7018c5d1909f1721018e30588ab018e3c9c84f8b4516ba29e403140c791562d7c53e8b89015e2d1c3c9833102b606ec7b28c6e815f182c031c37300c5024e030808d0cde024c046860b00c2001400a8073003619bc6de83df024a0b045228a3f148e392c4e58d75133a27dc0e78dfd0c7e190495284ff0aca160c05785b31ede270449380248127172ca794027802a01cc00d8027011a445c4e38d55000a0164337806127ee3e7490a402780b20184002801500e6006c046866f10ea2cd404980270e461e5c4ef899f13aa29143e78dbd0a1e41444558331072a36140dd90a91e6a1b62049cb2f00c201649fb8005011a19bc5938b3514d22c942b0806384ee1c8c8df821513be216449e914f09ae25244ea8a0912da271c25c85551e2a30dc109406180c60164030801480c7018c049800500b221d43c287cf0a1d024e00a8749002a018c72081cb0f9e0e0a031c063002a01944558cec80c70054049862900c6207417d87b9006d024e00a809311560192049c0150e92024c80a800500b20054046866f15ce031c3c2886710ca599c23a9223103607248518e4b02d20f7c8e49266818f11c475180368127016400a878b00c3018401b405980b2005404980c701a74bc477840c7802a016404980bf818e02fc45040c790362074140821c817f111427893ad0c0d024e00a80590d92105c03988750f9e335202cc09310c20164434809280b3005402c80c70d9201cc069843f02d203ac52280bf07a503ae4cf87232375034e00a80590171031e02c80150f9e00ec05fc8ab006e35cc400824a815f172c30585eb19c6263c7f34093802a016436480af012502e644d92d9236502be02c8015115602bc21a838b1b061c540638d6d113502be00a80b902d222ac02c807310ea02bc3c8887306de0e441c793f717262f8c4f38c2a815f0054a9a88ab011a19bc64a89c31d8242dc9014093a4ce0054039808d0cde36f452289cb0125016605f801500b221840aa4059802a01cc046866f10ea034c02c96690bfe131471a88ab255202bc4e689cb136629146de84a080b3055c00a80d3021a01cc00d88750daa3bc42fe844501d60d9412082f924fa01640ff962b10be0af41af8a45139602ba0abc01510c6055675c803681a7180436a86d7088a298499940bf802a0e4431481052066408c1b486d51c4902e645586ad0eb5005605c801506920234033866f017e05a4207801b0d36055c0bb815d0f0a05544e389ef23ee3b0436d8b89171618c40694155995626744448155110905de34d866f1b7a0f7c5228a3f0a92272c655899d05de2ca431f86410b0a098469089bb004a177c24b855b225e14ea0aec06702d2103c00d869b06922e440ae89c713de47dc76086db17122e2c318879101a7182c05880d282bb1a6c655899d11120bbc5878641035215ba0abc169081e006c1a48455118a1c341e482bd0a9228fc655899d11120556177863f0c8206a42c2856e821f1e0458f41098ffe00da05fc0b910560054046866f08123f045278a3f00ce01b48cb893d08f22fa4759801b0f461a6c39183a8817302343378015017e29144e5903f1a3204240b483d7147e26740338875017244b4036919717d2227c86f801b110a29b433186db0fd60afc9d0860b1c95042604680bf147e267403380b90cde103c00d869b0c7e14c441c8036817f019c05c866f10ee3f041e48169081e006c3e783351f86471205cca51149e272c2048169081e024e3e78334804b030c0b98152802b0054049801b004a023433780b914a2272c05f40b9811a019c34d866f110a1f7c05c89c7133a18fc74280368173019c046869b110a1f7c33780b90212278c57b4109811a19bc05fcec125662e8a05ccec11321) (ReplayFast.packedGroup 6 0x2694742821a811f2294091880118ca023c1254127807a22cc091880113ea3e248fc86d88247200445888990006048c40088b1024e2f720b5c7270e5213da093cea32226462a091c003080605ac40088b12516049c3a382212192162c0ed85c916da2ee45cb8b830e46277c09189711bbe2cec3ca80570c5a48820edd28b0f46000c039801b047a045c370825100322a645dc8ba9172e2e0c5f8877307a21c8c8a1913913be24f44cf8233046203cc078899513f6260c3ec83af0762053412a893103a6076c15d845e84ab254c13281f7095d09460019420847b09fc00c80030e462ee491c8b3a844320048f9421b800601cc00d85e917e23ed431f41279162049a109d18b2cf1083601b82028413000c5fb40eb81d61ee2101c00317e107fe407821c83d709dc32e87230ca2277c4d083bd229e03cc1a68a09134a12e44f283fb0c2618fa05cc4350172226c0f5836506023bc20fcc7d30f3907ae44b962b1de10776039801a81a707542fc40bf81a602fa0e8c091149d072e4cb8a512326119c68e8b29043506ee262835883731a94754419987b21efa000c3711af2309c8a08e2114a2293c00081fd12ce276c320863f018a069c24f8269125600940cc8152835736940a141a5829e267cb4941a18a6e14cc2d4419fab521ef43dc84510b32079a0ccc3dd068105861e4934d08d2155c0ea81d2800f1bb42f5857d000d04de08290330c0e13bc76c902306da113409b836102c23d0a0c9c4e5043906260718ddc830b49743db417f839e374441a86f280d322a48bf8069238105ee1228f6b1aa6495a0bbc8bf07de10bc8a28899231e06fc61f4169915205769568d9f10e1055e1ce918282ab0f3c60b403d916600f45198ef0807b22cc8d5803c828b229467641318b92187c0f5412580a209d447a4121848e45742324109842a4472083c8c91e9a06c2075c05f0f6d035e46480d719861a1c2e3871d0902214a06bc09f0b8e232497681b11092567a04fc8c901ad017e15782a900be08742a092cf013d03a6215904c81cb22d421b40d7a5de21fa068cf6b1be64eb477d40cb916a31d49eb84371036087200dc01b178d032602090fe818f0cc48da40b7a3fe0922059c9530a7d026e1e58997132a259c4c08341075e51bc17481ab018605cc05b409992ba0c62049d14518ce1112033c06717e500665b6800380060062046c99f04e101e666d964680eb33244038ced052a166c222405d89d2326202cc233081a0d4a017c61f00b100ae015802f04d5010e31181e90085016627487871be2425408586028077011453a86368073025c4b0402987263d9a013c85b2211008e5948da5048d008620d9238802b01e428f4005810632a2001c005000618bc00a80271186008c010878510e60e4415a8027021200860028021000600545738027004600e4461882b0c5e02640338029003600ec1c88059006e01748b680a90b8201963dc92d710a5017602c821d100a50fc960405983c204040a24039918618bc6c781e9072e051401c80592cce070c2488849083101661cb81e9118619ec51c40398c5e07a41cb8145233a230c05385c11472106439085970b36553c0cb84a915e6576a011c005004e230c4158021002a2b9c001809900ce148c01c802900360164082803b072e4674011821d0b821b04a6e402383d2041419491b5092236dc0ca825505f60824011918280b300e4014801b000a000c29180271056008400a8ae70c5e026403386010d82351c6bf803b90ea032201cc0050006148c01388c30f0a31dc7cb8cf10439009e0328002802b00143bc8003802a009c01c80750036199c01080050f9e000c52289cb12ce3a842ef8ba70e861c4c73f8b88800700dc00187cf00ea006c3338021000a248c02c8713171200ec5c84059974e2f6c01dc61b2d9500e6013801500ea006c3338021000a3a4c2ef89cb148a248c59587cf0e262ce2013c02101aa036406d802d002a01d400d80050f9e1f6c3ec8b3903a61c4c2128f2f1655005601080050132019c02c801b0cce00544f18a451d4a1f6c72e80370f9e1f641c188c30076158402e8a69164a074c10a8927003a035432184250a6200e4013401d803a0d0a02ec0d9003a38ac10a873b0e862d1c30d914e803b258c4b5893d19821ce42ef401593fe272c4b38015003a085402e80d90702177c53583471e2a035c1f2851880bb085400a8b2d1d261e042ef8c79095e1f6c3ec872902c501662078029000a026403387cf2ac200dc4618785137900ee00d8667004239746de82bd02d20f243868106804f3a948fe899f127a24ec42c8a5113f6271c5068979239a00746c9923319460bc47144021800a18ac04c8067004205a4013817f11861e44439840907ae275402c8131071e3e2c02e8075003608f488f803b165d0176002802700b20b4c046801a80b3429c02e86c10125009e0108169000a026403380271bce0a42013c005013200840b4806705220084002802705a6006c43a80990c5654d403382bd148a259c52087070616437c0318399149a4efa013c875000a0264010802700ce05a420496b9149e031c0148503211100ee24c837f0062433c540402790ea001404c80211bce5ae2010c00510ea103c013809b007602cc6f388c70c560c8402c878b004102ce00280990166019a01dc875000a009c04d840f0036)) (q (ReplayFast.packedGroup 6 0xcd218dc0670e4a09c413682550412047c4cf89a1259228546608c6d186e160c16341a38766019c3e487c70e4a09c41368297053211a4201840b074e09940d1925704aa082413a811f042a268442c8cc112da30dc1a282c709a200b20d1c40b04ca100c0ea8275042a4094205826506921d1c3e487c104e209b411e82f101b2068c4b4896b088a253466083370bba07544a0895f0e7a09d411c831b0702098a234c7a70897019c39292c8889309c413281711f7608f46e98274888b25ac6608725207e08f4087cdd31fe609d408782568883036c4e589670bbe1d0c87b43b380ce1f243e387250032106c1d987a725910ece00c841b0e4a09b41b08fd7111a1f7c3f987f505ea09d41ac821507660f5464e90f6876707c4130899f10b2260c4bc908307690d8600c841b074a09941b08f8285eb22fc7f441ed8cba18fa0e7c25f0e4a001c0e741d5870e0cc445f84031a6a1244040933706ce04340f641cf80ce000c80141cd87660ebc0a682c6835b0ecc3d6864482db06fc0b6414584a20d02095c1d5039e168202ec251051600cc13a4007841a36444528271000e08241788617012600f4023926304ae051444b889923aa3bc46a582f500ba213c3ca812a828b2294931880f1de2130a003c27103ba197412f820d1b2222943e487c70e4a09b400387df101e201c40681ad0436087412a86d7012600f40239145003209945fd840313be453c42c899f2d96282439e84b3130a278c6b58f0d0b0e112c32389a6800f22946dc827103ba19744528725000e0954049803d088222648ea844913be3aec4f8902c800f09c40ee865d114a1c942f1889723aa1a4c10e8591109a1dbc0a2821b11e2095c3ca827513be001a0d6c27103ba1974305825f1b221c942f1834704da1f7c4078807101a086c10e819d13be275450481ad0bd6023c354827509aa1dd40e68750835b364413881dd0cba182c12f8725035a1cf48a741ad900e086c0ee82710c16178c1a389d50bd613542f780e30d522824407880d043a1f7c32e872504da1d4411181ad0032111405593a304ca3a7411e400783ba178c1a389d50bd61354354872504e219740478a090f9209b405787f10032001c3ef918f0ea206740e6400793e227542f1834704e209b48b4800704c9051613881dd0cba22946648145100e1a4c0e2821d0732164412b884d07a21e2413a446589aa12cc47643839022229ca5b4093914a0e0c04942218442180a013c25f0436009c39592c888b3158c41b444f872208721dcc3eb10fe10dc1b383b9089d0c7631680570a4e170c2de8e55269a079a058c6ab016108ae115831c87870e3c1e140eb9f3203aa03ac8a500e905de01e817688af18ec36f444d8c761a3221cc63b0aa105b631d816c8037195c00d44378ca6006a06fc0df003510ce342801a8857192c00d415982b2006a0afc15f003505960b2801a88331a0c00d44178d9e006a207c6bf0035102635d801a87f71ae400d43ed8d02006a1f5c67f00350fa633e801a87cf153400d43e58d96006a1efc54f00350f5e2a3801a842320ac093409d8d560272015c02b04210f4e279909687a31e0475f43c391623a6a024c78f0091002e3c3800a877b0e24768416381061a22016c02d02c509be3c7826e806300c428c43a388624b4a0bbc18f02ed0e7e3c783e88733202450e43978ada3d1a1cac65d1d810e4630f930080bf0ac402f438f914a45f21c5c1b708dd013e02b878f009d0e0eb1a8ef086f7193c00d43798cb2006a027c2451032013c90b8eec86e743fc020824106e304141c6836886c70974138821b23da095a062c25117f609c413280191dce0f2c6138e21149e295c4c088ef057e0ebc2318461018a0aec0fd8c8286c30f2ca7f435f83a23de2001c003221101e600180788077000c01d43598006179a1a7c0030da50d1e00185e8867b000c347433580063ad2025c00300950476001811c8643000c893431f80063dca16cc00305b10bfe0018c4085f7000c30a42f9800641ca178c00329c90b86001839e8267000c0994135800604d2169c00329a10b2e0018c888583000c9f742bf800651ea15ec0032a6d0ad600195408557000ca3f42958006416213cc00304f10a2e00190f28503000c6da427f800618ca13bc003074509d60018b5484e3000c5e9426d80062a62132c003172d097e0018be484bb000c5f5425b8006217212bc003175109560018bb88497000c31c423d80062cea10dc00317b9081e001879883b7000c3d0416780061e7a093c00317f1048e8c4806c8177109c1778246811f263c4d089a50c8101ce00180bb011e048c093807317e23ed400184552b4e21dc51f966f17b904ae001812a8177200405d8f99151e059c62c8ef126fa076c9078f7524e1059e001880101763e640758a8f02ce14c4047812300e6081c00a90bb0f1249c41278d5f07922fc47da821b1dfe21da103c0bb151e20047cc8167024e115404780731ef61e1c7ca8e4d09c6432417f9312802b00543b140bb82ce14c440087b9011e048c093807301763f3417c820701064c4c8328789049e08f4001807317e22e0c7da821b1dfe340211ecef12432228205dc003011e048c093807301762f4c5f88b831f6a2ea46808a4513963b02110c4e5088a0db20edca8f18ee0872093c003011e2e5c0938bdd0e4600f440081231342) (q (ReplayFast.packedGroup 6 0x1c13282d304a208341908d9107d61f043e387c9117a21fc1e480c302ef33f483b40c38dc209b40f8893312be267c4ef893d132e25c44b1835303420d5201bcd9102ee099401e80370406097c00c80070dc209b4415818f0642019c16982510f8e1f244ef893d12e226544b18b0b249641dc0f8893312be030c1e481a1963604440f940c3831e0b4c00c826513be25c492589a1134a24f44b189fb04a2019c45e83a504da21fc32d8ed703f6068413a80c31a06082c52d825718f2338497c40c384da0064132825113be25c449e8963134226940d082750f8e1f2483b81d31226249c5858223138e0b8412b8133056a17642ef81170c1a035406186b101ed06863e387c920ee074c49382152686007478a81a083f70b34191845083e71f5422f82df063105de01e80370406006400383ef118221fc1908d910cb63b5c3438177065e019c49e89c712c607cc0f4823d01b218d442541f393be25c46ff848f1fc60874260840318e24e5c3ef92c902361aac12a41a18342190a01ec03d041907460e88c1683ab182480582f882ab0dd411e411b8bfe181c31180e3047a0dd41aa403d83aa001c6c888c917f6006412f8321023600f40ee83eb00ce21fc1e48859130a0ebc77587a702924b2434a8436807b00f408dc4030836046c033403d933e294442c89850f921f1c136803d076a0ebc0ba814f0792074c0f9815500cd07ce464887f1dae0cbc3af90a9256900f642c8979127628343d381f300ce00f4065825504363fc47ad8257047a17243168ca483e7267c52887a7182d06a64c18a51035107566c8820d17f609941e582510032101412f81d506421f1c3e4937f03e6083c14c8c9d1b8507ce5fd83cb080a09b406d802d03a61cc449389832272446c15f41d597f609941e582510032101412f826d03aa086c3958a2d127a06949bf899f228628244b180db130608cc1188dc3075e0b243d387c70e7e00b40e9874f09a6091a0eac1d517f609941e58019080a001c12f826d0786019c19089df127a267c52789631306370c16487c70351075613a8bfb04ca0f2c00c83210fa906a61d883af029e05343d3829703a622343578246834f428421b417384e238bc1324157868e095c12a90152899054e819860112fe055a087c99d1b01018603089c68023182481982088017036c1a14007800e019c005821b041a043c12f8d910f921c944cf8a512462019c138825f17f6086c00190070d4a1a9c35083470d2a1c944ef8a09133e28540a9840302e60994208841304c209244aa89a9034e0a6c0fd80111a72378c3b984d8834f09844dd872518da14e4008849b1bd634e43ba823482e7097c033821b02a609c445f83ef066e467c1e0865b0866106452d80ef02ca02147e4823d065e0a9490987a92a52037c1ce816682a709c434d90068017043c12f80071b221d1c00581a703aa09c439285ab0cba019c34d87c90f8e1c9413685db133e278c3208173040a24b4061c99f13c6294431f86410f4a030c0a981a91119069e138865d00ce1a6c3e4872504da09541048e090ca2267c4ef893d10b2453c4f18a5113aa271c3a184b70c7e190404785db0f4a1eb47ea81a702e6223448282eb0a69002e0878bfb04be001c0338d91041a1f243e3872504e209b417a8255068e0824704899f127a13144f98a51138e002c1328ee11f7e11fc442400b917e0cdc32d8c371da6478486b8133006208f43c38f95073207cc0058769101609bc12742f5841a043c5fd80071b220bd4201831b1ade0e0416983ef066e467c17f83c10866106452d83d902ca02147e48f1d1f2e4ea21c0c137020a53a40d1431b83aa08f418d8265079e0b4a18dc271117e0fbc1c0825705fe1bac13a42f59b2208340878bfb000e019c12f87c90f8e1c94138831b132e294417a83a6879f0f3c0d181cf123a32cc6798292879f262c21d824d076709dc1b243a784ca09b44438d1d074e1f7c3fa812b03a60174af443a7884e0f3c44342f583aa22fc1f783370cb60bd41c0825702660bfc13a8e1720910e0685e83991f2e03a41a2c16507810bd619b84330832021419783ef117e082c10a8fc904ea068c17f82f51eb2362c7cb429381b20dfc1498e2a866f22fcaf542ff917e0fbc17a935d10fe202472941d584e20bc430b8d6f04ad073e138823d066a038c418410f84be001c0338d91041a1f243e3872504e2043c34a83470d361a9c35281cf03aa267c12f826d1306285417f83af074e0f5423f42ff874a09c412f826d052e0a64130833703e205bc06d83d5057e05240a5843706f2012c20c8495010a154cb44858d09e2504c17f805d212d075620d83450031073e1a3806704be1c9410d8003039e0e045289231083600640ea806c874f0ed43d981490a620de21c0c25f06371c944cf41cfac5a0992087c25f041a3644003810f039d068e20b83e50439043e1d980670f921f1c392827104da068c18d87f30fea043c12a8209133e26844c18cc1134630dc2f781f1058e09840d383b4821f1f7c392810f074e112417a8275042a44bc4fd8380874f1c9467e4381a17a0e0218dc1a30766019c3e487c70636043c2254381a092095a087c7c90e4a09c4136841d083e0d1432e810f047a0e0488b8535247d0e0632e844113c6198a1a2c40b04ca100c13881d504ea409411e86eb04ae1e1c3088417021a) (ReplayFast.packedGroup 6 0x3aa0f1c12d1e590756809809e839b108421182c482ab055400c41b78d82343a0d6c21d055a14f20d4c0f301e2012a0d0c65d0c1617bc2ed80e31605066e39193d2832b10cc06ec15f215e066c06e83df00350646081862717fd063e45983311dee3d8c0ff418b82be10da0c0c3e708120dea09fc8c11cea0cac12940398d4e1a9444188372a7647c401c822a82770f5c1bd41079192330c1f792370b8e114c75d9131020d03e608181df2cce03e420b81c6825f0f9c3db412d921e1e54198830112de202413740c98f2a0cc405485bf1c2625ba04fc8c11dae1c8203dc15f0035004e0098d9080c34d341e0403b8cd2053403085d8806f0fac1bd40338cb6176a00bccaf002d00be06f84368027097c019821b0e5600bc00e8037000e08341c788bd10fe019c001803b0152004c204859f0d822a4403e82550ede3b2c12b40138b8202a4053838f00ce22f438e871726f204bc09d80130c5a0ee412a82570ee63b2a01dc033000e007410688bd005e21fc01d8037071e20a403d807d8b92214c42682d50f2a0cca03dc007003a00cc106802f117a21fc10d82570ee600dc1c7803b00ce000c12f83c90e560994622823d019201f201dc033006e001c106838f00ce000c01788bd10fe086c00e825f00b604cc03d824100b6095c45e803b10fe0f24132872b188a08f41b8807d9212095203dc8bd0436099413a8167000a4d344ab8bfa80b722f42e48ebb00f6340c429830100b501ee45e85c91d760c9c179805b8b9222f41b6836504ee04b48d2403b8eea1dcc13a8257064e340a019c20d005e001c45e887f006e1d1c00e803307e20b5c16a8bfb064200ec13a82951a061e241428287071a016a01dc07b04c900ce0178007117a007443f803b04be00dc1e48265013e17242e38257010a062c0c8819500fa00cc13a828b1b9d00ce09f8eed035e00ca09fc18f04ad01f613285c904ae04fc03e83690302063e1c6823d05f20364662830a83030dbc12b8dcf04e901f63a38295048a0d74546807c827f0db41b3824d048a09dc10e8ae7027e1c040e3409f805e001c45e8037013e214c42b8f970eba458c38e81c523b9027e003801d117a00bc43f803b006e027c193821d030207140e18dc683031c740da81b71b8d027e003801d117a00bc43f803b006e0e3c12f82751a760ccc3c3883d014a3aec126832104ae1f1c3e4809f03024e9c7d7418190ea1b8413682550c1a115c02e83d1194204c60c08482813f1c7438b937902760daa01dc0a90b822024429884d05aa1e24199402f806e001c32d802f0b82083445e8ed7007620241cc88530642095c1968275013e095430683d0813f004c03ec07d047900ee0038037005e083410d825f0262068403383eb003a099432d8ed700761aac12a88bd013e095c009823d05f21b1a098c25f04361cac0d080670006001c1068ed7117a00bc00e82650d2a4e5c16682d513be293c446840308160efc5fd410f8d56512204fc0a706720414098402f800e00bc37d86fd0d2a196c00e826504be027c1fd86c300821b14033820d1dae0c8c4298f97043600ee395803a813f00dc003818f04be001c01b801d04ca00bc34a810f04aa196c033809f1dae0c8401d409f84be00741328037013e080a087c65b03ba0fac06b810f00cd068601b8007031f0e3c106410f8406220495f8bfb02fa42340b2821d05420c8c0f383c9063e1f7c001824d0609027e13686ab257e2fec0be809f07920f8c2f8810f149e276c4c48640821f0bbc2b8409f8d56145443b810f147d00be01782550cb600741328037000e097c1068321071e0fac76b80670d5600ee4cf89e30c8218fc0a487a52592100c205908d17f500be00e8037000e08341c7802f1dae22f401d83ad23d61c2430f884d10a60cb40b3403ba1fe086c45e865b0262095c17c96ca805f3b5c45e865b005e095c09990ff007608f417c821d1f2e176419189cd10a6213c4d985a30ede1e2483682748077043401782570cb643fc1d6860703aa08f438484c50bb227344d9803b04ea0cb46a8403b8f02430200ec03b000e232400e887f0419007601d818f000e232401b825f0cb608341f58ed7065e06840f4870b0e1e08f404f81a909160dbc1c3827501b2085400e41a983c63e5c10d872b071e1f7c033840318e24b2435585ff04a90686003820d1dae0cbc01b865b0076063c464825f091e124c6a983890b82068411e871f04360364304872b1f51035e1f483ed010900ee00381a90075005e00b821c807700ec0c780071192083466181070b8e078c0f4838b0e2e08f406b86090c3e03647cb82570b26086a01dc18f000e232401d85c1035a0b2c38e820d2bde0e2c2408cc31e16035ca6f85990aed06b600381a9a46e08320d0c0070b822024977820c80770c8401b8d53031e001c49e8963041a0f244648cc30b8e1a1c38e871703d200ec11e907104e9063e003803704be09b41068321071e1f1c3e4806703420f241f78bfb134221644cf89a5130a063c0d4821d1efa4b6411e836f280d06a634a8579081207340d483ab03590686464887f1dae1bfc37d92ef065e167c6a9848e831f10c4194895b047a036446483c91986171c0c795b926fd02ae12280aa831f0ca4180885281871704204871c807b0d1410e4037818600dc01e8007041a36441f583368187097c01b81dd0032))))) (q (q (q (ReplayFast.packedGroup 6 0x554013804300ae09741b78347023e0a9c024811d028202a6618814c813f10cc04280a90299012602b878f143604bcb19821d0092211a041c65b04e21a6c226819b03ca065c10d8f571e42002430480e304aa02c4744408182aa009c1ac80fb001209541288043068e1e3c04088a900ce020c138805704ba00641b78d95090e047c04f82090cba02c40d08c35007d047e12f83211fae37e204fc083007a0f5c04f40fb81f6094404088a900ce0d640aa8027008609c408f86950d360dec1eb801282b30944454835906de11ec2438141233e04720a0c8cf2819047e10d8251010222a4033819b04b903ee43c808184a20d640aa8027008609c402b801906de020432d85730aea03ec3c78009143614a44f48255068e0824262821d1ace077c0678f2103820b3c246806907de019c5fd841b19f503ee040841904a20d640aa8027008609c412e801904da086c00980fb02d2084412a834704121c8c32891bf0696135c0f540fb843609441ac8155004e010c138825d00ce029634d819a8103094443f83ef010602041ac8155004e015c1b780fb0ada029400985e10f7a4c7c4678af305120a0c28e84811ead02961ac80a502a903ee07d825106b20554013804304e2015c2bb853102821e3c004852904aa0d1c10484c50bd627544ed811f03da0f5a08fc11f04bd050607d857704a20d640aa80270086086c009853104e20f5c32e87231342269431f869b068e05a403340fb84a20d640aa8027008630942db80fb03be0874a91801281f7009c128835902aa010c612808306de03ec009887f07de020c04080570bc21ef498f88cf15e6148414440fb84a20d640aa80270086309443f83ef014b015c1b7878f0026027e2f087bd1f9a0a22021c8c1027e48dc8d485c31985009e0aa835904a20b04021802701f609c409f8cc307de027c0098397097d027e033825106b2055409f83ef17f6056404f862304aa1aac0f488c1246e330c00c841b07920dbc0098133014a1c742b590130f7a1f7c14794ff11190296311860903d2230409f923719860fbc1fa83f70e0205b42bb85970a8a115c05281c5038612440a082b3019a1ee406787df0bba30d4446414195e654cc11f409f82aa09440f488c106b204fc91b8cc307de0fd41fb836f0e36027c2b585b90026548c98f821d15e6070c0a0415984a20d640aa813f07de0fd46619237002604bc1eb931f00360dec0df81ac81f7010c033825d004e0b0412b8019028e03ec092825106b2006412b814708661064042832b1986196c0aa836f025e05345fd8159054608740ef88790925056612b861700321ee43ef8c17230a293a0a6c2a9116e03a4215954c828f185c34d865d1c4e27cc4f889ef1396276c65585d90c7e37e4442820b096a12b42c28fbc81f71b84013804300ce0b040aa801906b209441b78d91007a04bc07d85d110fe330c1eb801b06f615dc0df944a824b1f0412f40fb84ae185c370803d17f6106c43d812f024a04cc07d4125864a2054a1f950d2a4612241eb81e5010903ee10e81df01ca10dc34a81a30386222413f8a510282272c74140e5837e05640de837b2cbe07ea01ec3ef04562a3c40980e90079009e02180670582095c12e826d02aa045c00c835904b209441b7821b004e230413880fb17f60fbc09287c11cd2097c12a95a901ca19740d1837b086e0f9c41380ea81cb185c2d787e508aa053407291ed13e60c1c71386f70d2a1a6c0e4837b09120f9c07441258b5e1f943bb826d02aa045c00c835904b2094422a865b029a03944f98a511c4e00e601c888681cb1f943bb85af029a54ec8f68617139626c470e814721ae3c3406d80e50ace12c4092850c829b185c2d787e50eee288c51489cb1c3a051c4fb90d701b6389c37b86a7049a24d40ec41479396185c2ed40fb84ae16bc10d87e50eee0064136835904b2094422a841b20c229445278a53139638744c08e811e1a47b4a9d8147076a0ebc30b817506760394336909c81cb279425d40278436010c03382c104ae00640aa835904a20dbc07283c919860fd41f78bfb083603ec91b825d04361f9412b8777029a15ac2dc802704aa133c8ab882104bd009e0f48623248a1a5402083250922523c013414d83d21c7404f86950c4622348688254828f20dca9d801305ba0c5c3d187dd053903ee2ab825d0fca1ddc13682710b5e41845288a4f14a6004c70e89811d023baca9d8149029a10641eb801a81cb010c033825d0436095c160815500320d64128813f10fe09c432d80e517f6418452781330c2e55d2072c25d04ae09441ac8155058204fc13885af10fe196c021806704361f943bb836f040e04cc3e0861704be03940748c31119e0ac452d828501f60c1c026814706c5039612e825704e216bc246848b03920c1c37b8a2506c5010e16080e50086086a072c25111520cf4009404383ba0b0412e804304e2197494882568087094412b815506b204fc0658135246e086c391804301ca09543ef8908849b3c34120872d04d1090678687510e9e08cc297414d8eee053c0a6815103e207d40948f0d04d21cb4264874e846b188c54781f284572a3c7cc87b707ce0f7c1eb80e9043a4d3c161420d8fda1732105c6e71e761734442412f902604ba102c1fb0f6d032613780a7019107fe3db930303f70f5c04241f380820e6a0f3c16522da) (ReplayFast.packedGroup 6 0x8745ac8277021a371a083c8151026041c207821c823312743e9807180e220da072c3eb020e4c0c0724107902a204c080c21d02ca10da07fc1830a7d03f63e88179030e052c1d840fb87f6039207cd30301ca103c2048bd881cb0fac01b83d707be4d34042802f02be42ba06ec3fb006d035e92c823c819f086c39183cb04e209b412a834713be26844ca8a09134a41ec06686630fa61f4429f81f1048e04a426b8d6a819b101c26e40c98e4e090a02cc9e518be0162063c15f0781030e10b84a281430f5c0f3801a809f0e34027408b8202022a048c40b191d020e00c92cb17f501161f3837a804f08f40aa82f6803b1f7c12e80a10fca08ac10d400384a20d640aa8027066201240228003202a03243ca890f12de08ec09c801c80070124022834704e200fc0ee806706b20944013833102aa00641b7808300ae03243ca812d121e25bc0f18851047622fc2d185c50406024409c8002812322140e88a5517f627dc9a786f50392261a041c0c7009201141a3803f03ba019c12a80270032095c04187df00261ffc10d8885099e02445284083804e0944041801c812335d470e80c30be5020e013835904a20244022803f03ba0944013800d0406095c024834704e2019c12a826d02aa045c00c845506b2133c041876f0fb203344f98a511dca1f6c0e68928819b35d470e81b30be5031e0248045068e00fc0ee8067004e05541ac8251018e0324096890f0436233c80387b904bd031e013835904a20c8439182810123086c5a187b6808b00fc0248255004e05541ac825106de011406382570122196c06b82d10c1a04cc8a78013013f0a043dc409184a2009c1b7835902aa031c0f4803f03ba29d40838203013e4d3c5fd8091141227544d7804504ae23243708067009209544158117003209640668fe925fa086c3b784cf1ad21c8c176834d16ee183409086b50be50336128802706de0d640aa80c703d200fc0ee8a75020e080c04f934f17f6024452784530806019c3ef8303111a087434a81bd086d030e1a68758813f23241f483ff018603a201fc251004e00fc1018081801a004a01fc04906b2094401383310032055408b84550102019c04f8bfb019a037401f80c90f2a243c4b7821b04761cac09c825e807f09c433082550d5609b480a80cf1aea155401f8a4f14aa29044fb8f4108e61f6484040dd804e05541ac825106de031c53a83b701d230c419040cd813e2fec128835902aa006401380490102019c198811708aa267c066821b0f1203240678a7510de03a2067ca5104aa1aac13890150cc23cec07e40cd8e8e0064024899f14a22914128835902aa009c0408067066209b41b780cd00ae1e54022896f1b2a09c416d82b91e821f6458780dc819b09544ef89d5021e095a04fc04904aa09441ac81550032009c04080670d560d7a040c33100e622cc0ad818f0f2a1e24190821b02ae1d7c8548a7480930944013804900e60072024c04906b209440138331003205541b780670026003410180810436027c0638a750792100c066943b0b8e17049a78bfb012225c4067811507f613d408d40cf84ae1dcc3918bfb0806178c08b80cf289e2fec0488a0916ee25c413682bf2bb2053c14782410f761fe421c8249092a245c0c680f706b5033e0a89450819b188c53a80c7066245b440181af0d8a10b407f860529ba0ffc552867310760a1204fc36f04a20d640aa80270092004c040821b001a080c0338257066209b400c8271013e020c3b7872303721f6407280f901f6033479d82610fb607c2066c11504a2009c00682030092095c0aa8a51149e272c0488bfb1f32460c06f80cd019e04cc30b8cf4822b0f7c3db40fb88421fe4119873281f33d0451f8cab01f2108439740f99e8228fc6558f3b0e4629144ff867502de06e41308c7912aa1e8c0fb81ff17f6106c6d040e58e46080c13680e52292208a072c69b0e461f640dc92b3148a29442398f3b05de168206ec1f104c23f5c79d40838662020c428409f801a09c410187df22da200c0e881df02062fec07484890792027c0e381650cc21a6c18f409f84e2080c34a84170cc20c7a041c00d04060cc42bd80830b76027c5fd8e8b03a1027e19880e90f6e45b441f8118810715ec8b8883f0f6d02061988789010241948138ffb155502063c4833114ea4bf44378f97035e1b14900404986b209440138155019204b448788cf0f720072014c1df0321009e160815506b2009c02b825d003209441b7804304e20204661802910fe22a403380130092020c12a8209013e03940ac811d01ba0214b2f82a9186203a2072c04304e2015c3c78113007a077c5fd80e50836006c67d84c50909027e1b7865d0ce202c410d803f022629440ef89cb0341020e024825d0012066c10d404984e2015c34a869b068e0dec21b862701f20f9c7928153043a04f4ad486f880530204128835902aa009c1b780290092019a014ccc300860774454844d005201fc0f28197064a28c42468f571e42087421786090c4e038c08a82b304aa0d1c61883210ca10126128808106b20554013804300ae09741b780830866021419580490012189c0a081630432027c34a8152813f0d640408433010a09441b78155004e015c19580490012050412e862701f20944440811f023a027c618821c809309441ac80810866021419588811986)) (q (ReplayFast.packedGroup 6 0x401b8095110e294400b92b30435005e1698067002600040318015006e097400c8095110e295c4778a5112e6259c132826d0dc2005c13a82150a2241dc585884b0d5e1ac41bb409580ce09943ef87e50436005c609827504460c5410a8dcd161500fe01f80c10129032669e8c13018320540204095807e129c69e408b9c7a0d5201fc4e91f5e00fa01bc61f0ede049c27490868003019c00a800104ca2fec01b808b06de000c1558e7b149e01c4048c78f11a1022e12e826500022fec01b8e7b14ae23bc12a801509f61b8404582ab01220f2c066409184ca39ec52b88ef14a2293c0388d7513960994205825504ba09b43c78245009e1da415e8091098a17ac359824701fd022e1328bfb1cf6295c4778a5112e6252c205826d003224944cf9321103e07f4391872701e20c4c47a893300a6022c121877f062a1cec135408b861a55a48c98110806f095412e8001002a1f7c3f287eb0fda086c01b8a5101a2095404a89730032267c9908729011500de12e87e504361f7c00a80d104ba1f943ef80370436005404ac50b055500de12e87ed0fd60994770824717f60834536803704b20aaa045c727035100de00c8bfb081609b401b89c7132603fc2f29009227225c4189898101f900de00c811b1279000612a808b006e293c00080708123095415e80d680e333a410d400184aa022c01b8a5112ce32ac5278265074a004c00a86e101f21aac64b8097018201c41a7899f009e1cdc39a82d300320d0c04885d3000101c61328255149e325c04b80c1022e1aac3a38a5112e6252c12e84fb00e2025405b8349009e09d418a8215223a09ac11c805311f22512060c2550d5629446ba896713960af411e920b0452036486a80e714ba00c205bc26504da0b4c00c924b205214448a080f10191025e132837f04a20a2c060823c80e3295c4778a531d0229446ba897304aa0974132826d09f6025c20a91f5061e006411e804f04ea0c54038409789f609b4132825d14a63a0452b88ef01ba09543558a5112e6293c05b809705790376209830d00e3464c3e98070812f325c3a3826504c2025c0258945042a09d411b804f1616006205bca531d0229444e5828d0452046201bc25d04ca004c61180f9043602dc1bf828b047a09d400a801318460dbc12880f9024e33a45048d6b1aca1314111831d07fa00dc2048820816f308c07c821b04da02da038c45900e102de3918a8b1bda3444123893d12c641dc29f408b84aa0974132826d002600543ef87e50fd61fb410d80f90d56022c52889671fca034405b834f0efe267c28587270e6e00647108f1504850346128828b0a1609d205bc25514a23f9452b88ef1aea25cc4a5825d0fca086c3f687df04ca13ec05b841523ea0c3c00c850b04ea0c5410a87d123264474015893f047102de5278a5112ce0954355825d0fca086c3f687eb04ca09b410680b700960f7411480db042a0af40a280c1809e09d205bc7ed0fd6152a045c6ab0436097413284fb165245446bc8143012e091c20182d3128a23cc285834f04ea0c5410a837d0096252480e911d00a6088c08b83b2809709b44fe8cf3192e3c54189882f009500fe02090cc802f13a430f90cd191a1e3c3628041212a180c3b5955f02160bf455d83c6802b0974033825704ca09b40098015007e100c16984150816104c5fd8f4901f6005c10d87e50116182422182f88117066cb6586af0cd2152a01fc25d00ce00fc941821a80c70fac06e80fb07f610dc02283df07e20aa40b2821d01be0efc18194fa807f0054099825d00ce095c13280130e8e022c5fd83cb016e0aac01f860905f206dc1b98019079607cc03188152c7d02de1e583eb07f610dc0a4946f130626044b38fbb061609d411e862306e6018c00c403f8dc200fc1b9823d01b20dfc865408b80261d1c00a813304ba095c13286e101ca005c01f860905f206dc11a40178116005c5478f9901d601041e08137269a0fcc07085cf1205022e21d817d102613c4068403f80ce09b400c803f0116450442c89a1133e453c3e886b10d5e25b46608a510cd20a4c24e8ded0395022e3948727012232ac610808b1a3a37b4594924b1942030402540918e4e1ca44e3899312c6177414691e70059022e6558c211a3a37b459480b71615005612e806704ae0994136801304aa022c20182d3082a102c2098bfb002a086c3f2872319b1005630680f90d561404123810d18461f7c3db90bb01220052086c2290a7d024613c8eed03b5022e12b82550c1a04cc12e806704da1b8443a808b04361f9449c8ff114121f4c3e88cb30bb204c42ee408b84ae0954306813304ba019c132826d002604345fd808b22a202443558d7714a200ec26389cb0bba03047f283ba8117004c12b806704ba04cc12a810d0556022c3e887d304ae019c12a810d17f609941e5860d04da1b8443a90cb023e036c241914e823f095c0338255021a047a045c26506de0dfc1288ce51dda022c11e411f97f609941e5825704aa183486790cb047a036c08f8245071a33940458364823f1c9c3948bfb079609b400c800318360eea08dc7270e522fec6558c211dc237b412481a91286456c1ad410d8c1a09b407c91510d5635dc5288229098e272c6ba8fe50bba44341dd40f987d603e2083c913048e103407a40e587f6039207cc10701f1005e40a8813002e) (ReplayFast.packedGroup 6 0x5c411e8695068e041400890330c0e189c12b804904362a9c1bd865b2d950126020805b17f500be0338005002e0b4c017804917f622241b08a4f051e027c4ef4049800a005c0248017000a079c0318061287e3492017c00305a6019c000827104ca005c002882b0d2a0d1c353805d005e086c391806317f601e41e5899f1306265c52883af08c239ec17482bb05c60262031c1e7269a41f401f402f800a005c00087ff005e419c3dc87b717f615ec036878913163a34428832d0565017634a801a80b73f4c036404183ce0104024c41901410106890934d07820f1421e82a9043a02141f3843300f500fe00d843708660212017c017000a1ffc3db83d7022a079c5478f9903fe4d341e08d25086600ba012c9f7125d003e659800e802f0004003400f93b6176c0128640800b001410d825d00ce066c002821b001e000413882650026019c34a869b002e2fec00d803f0866062a01fd34d0092004a00dc4190275005e391962c802b0d1c8014005802e018c52889cb04ba0004138826504da019c002865d072a445c01f8257047a002413a85111fe60062002c01700c629444d88967123e0974000827104ca004c3d180050036005440a9069034601040e7401b84ca019c5fd840b08920312002c01700c6295c4778a5513ee29446ba897312ce293c12e800104e209940098067041209547df86b71f463f94002805b05a6102c00d8bfa80b741a40ce898104da016c00d8bfb28de277c4c7911b0e4e09f200dd069102605940be801a80b709b400c80032282479c0b540058026099403380050806102c02d8bfa800b00040098747000a005c0318a5711de294412e827104ca019c02e830d08c2119c1e483cb0392075c5fd823d26060654102401780c629444d8891f00260974000827104ca1a541a381cf008241a400b4041820625fc303874104ad005e000827100ce1a6c1a3801700c6295c4778a4f130229444b3874704ca004c3d18005002a118c5fd8041079651bc0a291e7067e0ebc06a886c80c7003c03380631109006e1e083c7269a1ed420c801a80c7003c0338017110d012606b8084802f000413880670d360d1c34a826500260b4c205801717f501065fd8171047a374c155403f84e21a6c52789db0c7e190452889cb072a35d4136820904aa289c4c78fe7133d003e12e800104e2099400980670fbe1f943f587ed0436001401f804914a2293c4e589db0082100c169840b082a10445fd805b001e0e5488b82571fe608f2020c9cb0002019c009821b04ba09c402e80410cba0e5488b863f04ae08f429884e9182637247f981988083004c3d1800100ce010400a80c480bb25cc4a5821b04ca095467d8fe5098a02dc3b6822302120a52002c21b04ba09c41328003012e0a2c1bf800504ae04cc13a8295047a16bc30b876d1ba6131412a8347062217aa024c00100ce004c132803f0026097400080670fca086c3f687eb0fbe09c41328d7900320124201840b082a2fec02d865d001e3a7411e8ff31c32095a007c2710cba082412a8e9d0162003c25b809c80b74c0c10283f3018d0126444806680830974000827104ca09b4009801517f605c4224823d12ce3fcc2708256807f09743f587df04e20d1c34d8883002a2fec1e5809b1a0d005e00a8137102a204c4908334802b4c0c102843307e6057c21b9005034500163b78d61069d0006000809504ca019c009801704361c8c0028bfb079600544f3885904ea25b41b9830b047900565fd83cb0816086c39188bd04aa267c4c18a5113be279c1d789d504ea0a3c03280c90091001600080670026005c04a88bd241a017443f934d0b8e001412a803f0c1a00540688256800b22f443f934d0b8e016c02090ff000a1c749bc838b22c606d4924836704e6215a02ec0dd002500fe12a920d007e005c10d87a304ca22f4415887510fe0f249a685570b8e017403e916d00c618b41f040638e46311411e405d8d561c8c136825702663704478877313aa19a44fe80c30e89005e13287ff002e01745fd840b00c5037676b887d01af0aa40cf40d1a2da01f202dc61f075a0e4410e843b00b63b5c43e9416819b19a4872400582ce001204ac00100ce0b4c009801900061e8c13288bd00c6086c391809517f60f2c03c8275019a26844cf8859246a44e413d81a51346260c528896d04660afc1d78065067e054407b81f712b22462066cbfb133e260c1d78049051e032620782e6812b1c8c45e803f241a267c42c89df127a29444b6897913aa271c626835504ea038c0328255008218043048623052608f2032c6ab021e223412b87df0b921e54426406384ca22f43ff80170f722fec1478b7307960ebc3c48983061209d2024c8bd07d621fc0d38bfa807f22f41f580a12b59005e3ff88bd151e4c0c76b887f269a171c806878900c9005645e8609057a078465b872110fa1622000c001002a005c132837f051608f41b98274802f00540248000802b09740338265002a004c0008017007e086c3f2872300c658b45fd4063807e086c391825d04da018c4cf819b127a294435786b112c637b483b854a802f09740338265002a000400982d30032005c5fd809504361c8c060cfd720c102565fd806700320254443892514a2088c4b981890191025627480670032187c3ef8c1304463c04710401780320b4c12e8067002a))) (q (q (ReplayFast.packedGroup 6 0x4cc0a38617000a2fec0118971135e293c1fc40239966277c61b8022807f0064033827104ba08f417880d900be00fc002813304962fec20d84ca80bf1a6c0a3911704ae271ca7580ac80bb0004034917f115220448ea84012b3a087202dc059017a084a02cc00111520e1c05c405790660002029c00100d245fc454881123aa466201fc03f0f1e13a420b907e8053041402980292312064a027c105141a26cc81986070c4e13140274055848a222444284030fbe02ac3b680e3098a17bc73e8b9c80a7189c5fe401b800210a452f8f49233e0abc02f816502be087404287b70b3e006a027ca6713f1001600083ef0009003e32e8f3b0416348400740458cba34ba01fcc8d1eb2044c4f692eb07be0de2002c04f2b5200fc0d18589231e00140ff403f808a0402002c00107de01fc0af807b007e0f9c002404f800210cc20c8085055202a201ec03d0001012e30482bd05f201261d6844e808f0fbc09f40178002230407480168047008c2ee404380d6455470140418f1e210200bcf491dae005a01bc03705b100c61f58180805f1c7432d88ec80570d2422a86ab19ba454417784030ade495c148402580860002011c0d5088d00460088000802f57ac0004011881e002e00d81b0800f000446095ea800300040ee802304da0994138865d000e0bc4104861704ae002c0398093002e097c190801917f610141e58d6f004a02344ca86e91b95002e138861704ae0824178860904ca0974005812700e225240088e11020a09d41458215062a098c11182208023086c3918019000605dc3e98059144228244f8897103ba19741368011056e152c34c87e70de635ac41b845d098a022a008c9f1132a197434e817e8017097430b825704ca09b404b800909d209d41a78215062a002c4a48263044649c4009400b842a27f467987d10016407c1a18f1503a6175423e4007804600040088073000d0096516821a8023004410d87230002077401182710cba099412e8127004a1f44015828b06fe09d411e802f135e27544f88a090062384412b85af00921bda018c2710cba169c497821b0fa21c8c1368255068e11947e387d3011e08ba017c01100e100ae00081dd04ca008c138801104ba049c012865d005625244ca89d513e22884017804704e209740ee865d0b4e0994497821b0fa209b424e87d3006207d40f8823d11ee04a426f836300a6384413a821504d500c632e81d701b20bdc0438e9f1baa085402a402f84e2077432e85a7125e09b412a8347019e45647e38e89254a2fec11e80e30b5a10fc1b3836d093a0e341118275042a098a015c00103ba0994011827100220974012865d196633cc06690d70bb20d5c009833f07920f2c5fd8d5f2082022402f8184804b086c32e826d0032000c02c8047004a27c449785a70a95009602380590e4609b46598a2d07a61f4c86b85d9079614fc018835712a608c414f820080230004011827104ca0094001828b06fe09d411e8075009e004400940258002008c012800100e6008c003402583ba09c432e826504ba010448e894912e226544ea89f11442009405f8255068e3f1c8c691590056095c11e804f069d00ae138825d0cba169c132892f04da09541a3918d22b24a943788257047a16b4069804f04ea0854135802b04c6014c1238de111ea0f6c0f8402584ba0774138865d04ca011c017876f026a0d3c0128009047a073c34a8172804b09c432e8019008e24bc1368255068e0d4495285eb047a168c2d684c500ae14a42558ed313a225b4012816b229d011e06d83dd212d00be00c827104ba077432e85a7125e00bc0234049896e0f442d781f8805f1d1c136888100261e8c408802f0fa2137c29f8257048e304c2068950808f0064138825d03ba19742d3892f04da09541a383511d1217ac07884c5002649c4111853f020e40a2020c25d0e8e0774138865d04ca09b46598cf3019a0a3488b839521ae176411e825706ae12cc0208349009e09d41a78315074223d448a89a7017e014c12a834704d6251c4a78d5513ee24bc2d380f509b617b2020c35719e6006401280310e52004c40887b9051e080411182250eca1e3c13a402f9e7a1492011c00100463c1c00940238002099413680190006004c3d180730706008c12e821b17f60164391893d133e10141e5896313060cfc1d79077016607da012c21707b6370a011c8a7292e07bc8c5822724b9005e4528046802301cc12e81dd0cba095c09982d9043d00162c486d8800300040028017002200bc132827100ce1a6c32e8e9d047a00941048617020a095c8338e11043609d414582150046294452789ff0949008e3ba821511ba2ca44448da50356008c201804b11e60db44a480531ab10096033827104da1e8c4158049004a2fec03687571fa601c452740258cba1a6c1d2805b149e2954012804080b70e9432e869b16520bbc4448041132a27c484986f10dda02ec22e846d00de0a344e38d2f08b60582020ccb321ae0102024c65d0d360e544e389cd196632ac62989f116520bbc84986f10cbe0ea409587230ee6085c63c4041996617642598c9704fa003a017c011000a005c000826504e2019c00c8d1b0d361974527914113b60a0457b4011802e00140008265005e00440208bfb00ce102c024821b201e2222008c00104e2019c1328005002e00bc0208bfb0816) (ReplayFast.packedGroup 5 0xc4c31f91db0415003e0138209068e09c412a825d13aa35d452888eb17f6003c002402d80260064008805300ce00bc08b827104ba095c2d78027202a0b641a3825504da0964099802d028e03c40028bfb11d63f745288425136223cc76e402f8022014c00c825700ce009c12a823d01da00b6138802704aa09740a386b7000a35d40518bfa80230004008839f002200b4009800103d2095c12283870196019c460802704aa04cc3068da91efa354c1e680312b3a13142c786ab005d00b60088013004e0bec11e82450002032c0338255026643546d49395138e354c0718d55241600c2008c033004a004c16c800100660e4c0f488c1026600b41f58031002208741928c6a805b095c013825500021834065806704ba1aac01b893b127a382462989c70fa21f4c2638c790bba083c01640378002032c0018047004e095403386ab04ae1834000801904da09745fd841b007604fc1e48c1b088d00ce00c8003004e00dc009823d0032000c00080cb00ce009c12a82bd01b2044c053801717f6559c20d89711ce632cc3558033002100de12a823d05f600dc00940398d56194201bc0ed0002032c033813321aa271c6108d552ace482c07c8bfa804f004c013800d0001009e0138001002600dc0bd8003008204cc01c823d05f203642ee89c713a224f44b6873b068500e60008041118207a4311813f24d2330c1fa906903a900de0008027043600dc1b983a3047a012c06c80390b26095a01cc61f009100de10d872304ba009c01c80670fca00040098037000600644ef89a110b22824660896d14ce3c343e984c5007e095c09987d1099200b42ee834105f20f2409f403fa60a0e4434a8017010500e602b8012804f00040138029915205740094027802600260048271004e019c00082ab07de484c00d8045047a271c88b4027801209d4033825d0032009c10d822d21e1009e0338009055600640018275042a09c412e803d0d36051c32e802704ae189c274802920d2040c301402989d20d3c609822307b21efc2988c2507fa18fc29389e3009a252c133400984ba019c000800902f6086c3f2834904b209c422a81270e4600fc00d8bfb009e00e408b8029020a110c1c28257024618244be85af034623e430380510375013e033800904e200040bd821b007e006c5fd8723024e09743f2826d007200a40828257024606e40d187d10fa6013c4b48a5320f20b1c4434039801209c4033800102f6086c093825d04b2115411e87230fca066c4cf80ef0dca288c5288038807f029412e40098032002412e8067043609c439180a5000a03045fd400980060064033827104ba09b401f800904ae)) (q (ReplayFast.packedGroup 4 0x85400980011cce22a421a88990b3e0774138800304ea26dc1de823d0cba415a005c25d0016095400481248017097409280030556006c03385e30002297c0a483ef04e20974005821b0412197402280b11a2e27bc4ed85a7149e00aa005c6710035000e001800581020002001c0010006001402d8066800b004c013825d001e086c3f28723002a009c12a825d001e086c3f2800100061c8c09389df1412293c74882231b52100c6a9888d0d5600c2001c0130032003c10d8723024e009c12a826d04ba000c03381dd00ae09c41a382090fa219747048465127a277c32884d7138e282407980f10fa6033411740039102003c10d802704aa097400183470ce2001408e4003804e003c093800b0032086c3918003004a095411e82bd01da00e4018801700422fea005c21b04aa097412b800b00ce015c1388347254d002e30684cf0e4600043f28e691d323b2c138869507d6002a007c011004e003c00083870122405402c8067068e09c4136825d0266008c4d789d5149e0152007c0130022014c033802d09f60064013834704e21d1c12a826d0412003c35b85eb01e2000c017800517f623ac20d8fdd14a2293c3948727062625cc4c082691282380c495804305ca02d2017c26d04ba000432e802f133e3f744f18a5117f60fbc8e2402f9fce) (q (ReplayFast.packedGroup 2 0x22005c271000609d4005801904da000400781dd11521974009805d02ba086c12a8347015d003e138800304ea002c00c826d0002019c009800d001209741a78255068e0aac007803d003a086c11680771aca007c21084231412135c2848260801f19740a380b1006a00bc2f5400b8002020400182750016) (ReplayFast.packedGroup 1 0x96c000801300062fec00b80071dae0aa46184003800a0004009805700ce000c1484001801608240008029001608240008013001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2178986 : (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) p2178986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h25 h26 h41 h42 h50 h54 h58 h59 h60 h61 h64 h106 h122 h188
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u114 := (R u50 Z2541 50)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2834,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z814 u25 25),Z3780,(R Z814 u25 25),(R Z814 u25 25)⟩,(R Z1533 u90 90),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u70 Z278 70),Z3211,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3919,Z996,Z996⟩,Z1627,Z2359⟩,⟨⟨Z506,Z3376,Z506,Z506⟩,⟨(R u71 Z1155 71),Z3995,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1802,Z2466⟩,⟨⟨(R u6 Z651 6),Z3591,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u26 Z1389 26),Z4086,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u7 Z1968 7),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z3827,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1552,Z2255⟩,⟨⟨(R u71 Z309 71),(R (R Z3263 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3937,Z1032,Z1032⟩,(R Z1661 u41 41),Z2388⟩,⟨⟨Z548,Z3436,Z548,Z548⟩,⟨Z1191,Z4013,Z1191,Z1191⟩,Z1842,Z2487⟩,⟨⟨(R u7 Z691 7),Z3623,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1425 u90 90),Z4105,(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2005,(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2894,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3874,Z929,Z929⟩,Z1575,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3306,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3955,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1744 u106 106) u114 114),Z2413⟩,⟨⟨Z576,Z3500,Z576,Z576⟩,⟨(R (R u26 (R Z1292 u25 25) 26) u58 58),Z4033,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R (R u26 (R Z1292 u25 25) 26) u58 58)⟩,Z1881,(R u50 Z2557 50)⟩,⟨⟨(R u71 Z729 71),Z3689,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4134,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2045,(R u54 (R u50 Z2754 50) 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3090 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3899,Z972,Z972⟩,(R Z1609 u64 64),Z2332⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3325,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1118 7),Z3975,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,Z2435⟩,⟨⟨Z618,Z3550,Z618,Z618⟩,⟨Z1356,Z4067,Z1356,Z1356⟩,(R u6 Z1920 6),Z2639⟩,⟨⟨Z772,Z3735,Z772,Z772⟩,⟨Z1496,Z4157,Z1496,Z1496⟩,(R (R u42 Z2143 42) u58 58),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2838,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3786,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1537,Z2223⟩,⟨⟨(R u7 Z286 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3923,Z1001,Z1001⟩,Z1634,Z2371⟩,⟨⟨Z513,Z3384,Z513,Z513⟩,⟨Z1168,Z3999,Z1168,Z1168⟩,Z1823,Z2472⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1407,Z4090,Z1407,Z1407⟩,(R u7 Z1977 7),Z2680⟩⟩,⟨⟨⟨Z35,Z2858,Z35,Z35⟩,⟨Z903,Z3831,Z903,Z903⟩,Z1561,Z2259⟩,⟨⟨(R u71 Z313 71),Z3294,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3941,Z1039,Z1039⟩,(R (R Z1687 u105 105) u113 113),Z2393⟩,⟨⟨Z552,Z3443,Z552,Z552⟩,⟨Z1198,Z4018,Z1198,Z1198⟩,Z1848,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z700 7),Z3645,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1431,(R Z4110 u60 60),Z1431,Z1431⟩,Z2022,(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3879,Z937,Z937⟩,Z1581,Z2306⟩,⟨⟨(R u65 Z399 65),Z3310,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3961,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1749,Z2418⟩,⟨⟨Z580,Z3509,Z580,Z580⟩,⟨Z1322,Z4038,Z1322,Z1322⟩,Z1889,Z2600⟩,⟨⟨Z739,Z3708,Z739,Z739⟩,⟨Z1481,Z4138,Z1481,Z1481⟩,Z2054,(R u54 (R u50 Z2760 50) 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u122 Z3094 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z976,Z3903,Z976,Z976⟩,(R Z1613 u64 64),(R u42 Z2336 42)⟩,⟨⟨Z480,Z3333,Z480,Z480⟩,⟨(R u7 Z1126 7),Z3979,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2442⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4072,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u54 (R u6 Z1925 6) 54),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z784,Z3749,Z784,Z784⟩,⟨Z1505,Z4161,Z1505,Z1505⟩,Z2188,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2843,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z856 26),Z3792,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1541,Z2228⟩,⟨⟨(R u7 Z295 7),Z3246,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1006,Z3929,Z1006,Z1006⟩,Z1638,(R Z2380 u106 106)⟩,⟨⟨Z522,Z3390,Z522,Z522⟩,⟨Z1176,Z4005,Z1176,Z1176⟩,Z1830,Z2477⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1411,Z4096,Z1411,Z1411⟩,(R u71 Z1993 71),Z2690⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u54 Z2863 54),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3839,Z913,Z913⟩,Z1565,Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3298,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3945,Z1048,Z1048⟩,(R u42 Z1698 42),Z2398⟩,⟨⟨Z561,Z3469,Z561,Z561⟩,⟨Z1207,Z4023,Z1207,Z1207⟩,Z1852,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z706 7),Z3654,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4124,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2033,Z2713⟩⟩,⟨⟨⟨Z162,(R Z2908 u118 118),Z162,Z162⟩,⟨Z947,Z3883,Z947,Z947⟩,Z1585,(R Z2324 u105 105)⟩,⟨⟨(R u26 Z424 26),Z3316,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1091 70),Z3967,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1757,Z2422⟩,⟨⟨Z599,Z3515,Z599,Z599⟩,⟨(R Z1343 u25 25),Z4043,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z751,Z3715,Z751,Z751⟩,⟨Z1485,Z4143,Z1485,Z1485⟩,Z2062,(R u54 (R u50 Z2765 50) 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3098,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3909,Z981,Z981⟩,Z1618,(R u42 Z2342 42)⟩,⟨⟨Z490,Z3341,Z490,Z490⟩,⟨(R u71 Z1139 71),Z3985,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3574,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u26 Z1376 26),Z4076,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u70 Z1944 70),(R u50 Z2648 50)⟩,⟨⟨Z790,Z3759,Z790,Z790⟩,⟨Z1516,(R Z4165 u60 60),Z1516,Z1516⟩,(R (R Z2194 u41 41) u59 59),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3823,Z872,Z872⟩,Z1546,(R u42 Z2236 42)⟩,⟨⟨(R u71 Z301 71),(R (R Z3259 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,(R Z3933 u60 60),Z1022,Z1022⟩,(R u1 Z1650 1),Z2384⟩,⟨⟨Z528,Z3427,Z528,Z528⟩,⟨Z1186,(R Z4009 u60 60),Z1186,Z1186⟩,Z1834,Z2483⟩,⟨⟨(R u70 Z679 70),Z3617,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4100,Z1421,Z1421⟩,(R u71 Z2000 71),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2890,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3861,Z924,Z924⟩,Z1570,(R Z2275 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3302,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3951,Z1057,Z1057⟩,(R u50 (R u42 Z1710 42) 50),Z2409⟩,⟨⟨Z570,Z3473,Z570,Z570⟩,⟨(R u26 Z1280 26),Z4028,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R Z1874 u5 5),(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1457,(R Z4129 u60 60),Z1457,Z1457⟩,Z2039,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z188,(R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z188,Z188⟩,⟨Z951,Z3895,Z951,Z951⟩,Z1590,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3320,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R Z1105 u118 118),Z3971,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1768,Z2430⟩,⟨⟨Z610,Z3522,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4047,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨Z760,Z3721,Z760,Z760⟩,⟨Z1490,Z4153,Z1490,Z1490⟩,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u54 (R u50 Z2770 50) 54)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3196 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3913,Z986,Z986⟩,Z1622,(R u42 Z2348 42)⟩,⟨⟨Z500,Z3357,Z500,Z500⟩,⟨(R u71 Z1148 71),Z3989,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,Z2462⟩,⟨⟨(R u6 Z644 6),Z3579,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1381,Z4081,Z1381,Z1381⟩,Z1958,Z2654⟩,⟨⟨(R u1 Z802 1),Z3763,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u90 90),Z2203,Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3782,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u70 Z279 70),Z3231,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3920,Z998,Z998⟩,Z1628,Z2363⟩,⟨⟨Z507,Z3378,Z507,Z507⟩,⟨(R u71 Z1156 71),Z3996,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,Z2469⟩,⟨⟨(R u6 Z653 6),Z3593,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1392,(R Z4087 u60 60),Z1392,Z1392⟩,(R u7 Z1971 7),Z2666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3828,Z898,Z898⟩,Z1553,Z2256⟩,⟨⟨(R u71 Z310 71),Z3291,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3938,Z1034,Z1034⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨Z549,Z3437,Z549,Z549⟩,⟨Z1193,Z4014,Z1193,Z1193⟩,Z1844,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z694 7),Z3625,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1427 u90 90),Z4107,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2011,Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3875,Z931,Z931⟩,Z1576,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u1 Z373 1),Z3307,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3956,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1745 u106 106) u114 114),Z2414⟩,⟨⟨Z577,Z3501,Z577,Z577⟩,⟨(R (R u26 (R Z1293 u25 25) 26) u58 58),Z4034,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R (R u26 (R Z1293 u25 25) 26) u58 58)⟩,Z1883,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u71 Z730 71),Z3690,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1478 u125 125),Z4135,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2048,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3091 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3900,Z973,Z973⟩,(R Z1610 u64 64),Z2333⟩,⟨⟨Z474,Z3327,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3976,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,Z2436⟩,⟨⟨Z619,Z3563,Z619,Z619⟩,⟨Z1365,Z4068,Z1365,Z1365⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z775,Z3737,Z775,Z775⟩,⟨Z1497,Z4158,Z1497,Z1497⟩,Z2170,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2839,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3787,Z845,Z845⟩,Z1538,(R u42 Z2224 42)⟩,⟨⟨(R u7 Z287 7),(R (R Z3236 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3924,Z1002,Z1002⟩,Z1635,(R Z2376 u106 106)⟩,⟨⟨Z516,Z3385,Z516,Z516⟩,⟨Z1170,Z4000,Z1170,Z1170⟩,Z1824,Z2474⟩,⟨⟨(R u70 Z667 70),Z3606,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1408,Z4092,Z1408,Z1408⟩,(R u7 Z1978 7),Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3833,Z905,Z905⟩,Z1562,Z2266⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3295,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3942,Z1041,Z1041⟩,Z1693,Z2394⟩,⟨⟨Z553,Z3445,Z553,Z553⟩,⟨Z1200,Z4019,Z1200,Z1200⟩,Z1849,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z701 7),Z3651,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1442,Z4111,Z1442,Z1442⟩,Z2023,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3880,Z939,Z939⟩,Z1582,Z2311⟩,⟨⟨(R u65 Z405 65),Z3313,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3962,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1751,Z2419⟩,⟨⟨Z586,Z3510,Z586,Z586⟩,⟨Z1328,Z4039,Z1328,Z1328⟩,Z1890,Z2606⟩,⟨⟨Z745,Z3710,Z745,Z745⟩,⟨(R u26 Z1482 26),Z4139,(R u26 Z1482 26),(R u26 Z1482 26)⟩,Z2059,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3095,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3904,Z977,Z977⟩,Z1614,Z2339⟩,⟨⟨Z481,Z3335,Z481,Z481⟩,⟨(R u7 Z1127 7),Z3980,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2450⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1373 u123 123),Z4073,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1935 70),(R Z2645 u123 123)⟩,⟨⟨Z786,Z3756,Z786,Z786⟩,⟨Z1509,(R Z4162 u60 60),Z1509,Z1509⟩,(R (R Z2191 u41 41) u59 59),Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2844,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u50 Z858 50),Z3803,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1543,Z2230⟩,⟨⟨(R u7 Z296 7),Z3247,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1009,Z3930,Z1009,Z1009⟩,Z1639,(R Z2381 u106 106)⟩,⟨⟨Z525,Z3422,Z525,Z525⟩,⟨Z1178,Z4006,Z1178,Z1178⟩,Z1831,Z2479⟩,⟨⟨(R u70 Z674 70),Z3614,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,Z4097,Z1418,Z1418⟩,(R u71 Z1994 71),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2869,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3840,Z916,Z916⟩,Z1566,(R Z2270 u106 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3299,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3946,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u50 (R u42 Z1701 42) 50),Z2399⟩,⟨⟨Z562,Z3470,Z562,Z562⟩,⟨Z1210,Z4024,Z1210,Z1210⟩,Z1860,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z714 71),Z3656,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4126,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2034,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z163,(R Z2909 u118 118),Z163,Z163⟩,⟨Z948,Z3884,Z948,Z948⟩,Z1586,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u42 Z425 42),Z3317,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1095 70),Z3968,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1758,Z2424⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4044,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1901 u69 69),Z2617⟩,⟨⟨Z752,Z3716,Z752,Z752⟩,⟨(R u26 Z1486 26),(R Z4144 u60 60),(R u26 Z1486 26),(R u26 Z1486 26)⟩,(R u42 Z2130 42),(R u54 (R u50 Z2766 50) 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3103 u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,Z3910,Z982,Z982⟩,Z1619,Z2343⟩,⟨⟨Z493,Z3351,Z493,Z493⟩,⟨(R u71 Z1142 71),Z3986,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3575,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u26 Z1377 26),Z4077,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u70 Z1946 70),(R u50 Z2650 50)⟩,⟨⟨Z792,Z3760,Z792,Z792⟩,⟨Z1517,(R Z4166 u60 60),Z1517,Z1517⟩,(R Z2195 u59 59),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u90 90),Z3824,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1547,(R u42 Z2238 42)⟩,⟨⟨(R u71 Z302 71),(R (R Z3260 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),(R Z3934 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2385⟩,⟨⟨Z533,Z3432,Z533,Z533⟩,⟨Z1187,(R Z4010 u60 60),Z1187,Z1187⟩,Z1837,Z2484⟩,⟨⟨Z682,Z3619,Z682,Z682⟩,⟨(R Z1422 u90 90),Z4101,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u71 Z2002 71),(R Z2695 u114 114)⟩⟩,⟨⟨⟨Z88,Z2891,Z88,Z88⟩,⟨Z925,Z3866,Z925,Z925⟩,Z1571,Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3303,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z3952,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2410⟩,⟨⟨Z572,Z3479,Z572,Z572⟩,⟨(R u26 Z1281 26),(R Z4029 u60 60),(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R Z1875 u5 5),(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u71 Z723 71),Z3663,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1462,Z4130,Z1462,Z1462⟩,Z2040,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z189,(R u122 (R u121 Z2973 121) 122),Z189,Z189⟩,⟨Z952,Z3896,Z952,Z952⟩,Z1593,Z2329⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3321,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1110,Z3972,Z1110,Z1110⟩,Z1769,Z2432⟩,⟨⟨Z612,Z3524,Z612,Z612⟩,⟨(R (R Z1348 u25 25) u59 59),Z4063,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨Z761,Z3722,Z761,Z761⟩,⟨(R u26 Z1492 26),Z4154,(R u26 Z1492 26),(R u26 Z1492 26)⟩,(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u54 (R u50 Z2771 50) 54)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3197 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3914,Z988,Z988⟩,Z1623,Z2353⟩,⟨⟨Z501,Z3372,Z501,Z501⟩,⟨(R u71 Z1150 71),Z3990,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2463⟩,⟨⟨(R u6 Z647 6),Z3581,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1383,Z4082,Z1383,Z1383⟩,(R u7 Z1962 7),Z2657⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u90 90),Z2205,Z2829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2836,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,(R Z2221 u123 123)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3921,Z999,Z999⟩,Z1630,Z2365⟩,⟨⟨Z510,Z3380,Z510,Z510⟩,⟨Z1158,Z3997,Z1158,Z1158⟩,Z1808,Z2470⟩,⟨⟨Z656,Z3596,Z656,Z656⟩,⟨(R Z1400 u60 60),Z4088,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u7 Z1974 7),Z2678⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2856,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3829,Z900,Z900⟩,Z1555,Z2257⟩,⟨⟨(R u71 Z311 71),Z3292,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3939,Z1035,Z1035⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨Z550,Z3439,Z550,Z550⟩,⟨Z1194,Z4015,Z1194,Z1194⟩,Z1846,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 Z695 7),Z3629,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1428,Z4108,Z1428,Z1428⟩,Z2016,(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3876,Z933,Z933⟩,Z1578,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u1 Z379 1),Z3308,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3959,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1746,Z2415⟩,⟨⟨Z578,Z3505,Z578,Z578⟩,⟨(R (R u26 (R Z1294 u25 25) 26) u58 58),Z4035,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R u26 (R Z1294 u25 25) 26) u58 58)⟩,Z1884,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4136,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2049,(R u54 (R u50 Z2758 50) 54)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 Z3092 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z974,Z3901,Z974,Z974⟩,(R Z1611 u64 64),(R u42 Z2334 42)⟩,⟨⟨Z477,Z3328,Z477,Z477⟩,⟨(R u7 Z1122 7),Z3977,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,Z2437⟩,⟨⟨Z622,Z3564,Z622,Z622⟩,⟨(R (R Z1370 u89 89) u123 123),Z4069,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1923 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z777,Z3739,Z777,Z777⟩,⟨(R u26 Z1499 26),(R Z4159 u60 60),(R u26 Z1499 26),(R u26 Z1499 26)⟩,Z2177,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z847 26),Z3789,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1539,(R u42 Z2225 42)⟩,⟨⟨(R u7 Z292 7),(R (R Z3237 u59 59) u61 61),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z3927,Z1003,Z1003⟩,Z1636,(R Z2377 u106 106)⟩,⟨⟨Z519,Z3386,Z519,Z519⟩,⟨Z1172,Z4003,Z1172,Z1172⟩,Z1825,Z2475⟩,⟨⟨(R u70 Z668 70),Z3610,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1409,Z4093,Z1409,Z1409⟩,(R u71 Z1988 71),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u54 Z2860 54),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3835,Z907,Z907⟩,Z1563,Z2267⟩,⟨⟨Z315,Z3296,Z315,Z315⟩,⟨Z1043,Z3943,Z1043,Z1043⟩,(R u42 Z1695 42),Z2395⟩,⟨⟨Z559,Z3446,Z559,Z559⟩,⟨Z1202,Z4020,Z1202,Z1202⟩,Z1850,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z703 7),Z3652,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1449 u25 25),Z4112,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2025,(R u54 Z2710 54)⟩⟩,⟨⟨⟨Z141,(R Z2906 u118 118),Z141,Z141⟩,⟨Z942,Z3881,Z942,Z942⟩,Z1583,Z2317⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3314,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z3963,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2420⟩,⟨⟨Z590,Z3512,Z590,Z590⟩,⟨Z1330,Z4040,Z1330,Z1330⟩,Z1892,Z2607⟩,⟨⟨Z746,Z3712,Z746,Z746⟩,⟨Z1483,Z4141,Z1483,Z1483⟩,Z2060,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3096,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3905,Z978,Z978⟩,Z1615,(R u42 Z2340 42)⟩,⟨⟨Z484,Z3337,Z484,Z484⟩,⟨(R u7 Z1129 7),Z3981,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,(R Z2456 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3570,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4074 u60 60),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1938 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z787,Z3757,Z787,Z787⟩,⟨Z1510,Z4163,Z1510,Z1510⟩,(R Z2192 u41 41),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2845,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 (R u26 Z860 26) 50),Z3805,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1544,Z2232⟩,⟨⟨(R u7 Z297 7),Z3257,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3931,Z1013,Z1013⟩,Z1640,Z2382⟩,⟨⟨Z526,Z3424,Z526,Z526⟩,⟨Z1181,Z4007,Z1181,Z1181⟩,Z1832,Z2481⟩,⟨⟨(R u70 Z676 70),Z3615,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4098,Z1419,Z1419⟩,(R u71 Z1997 71),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u54 Z2875 54),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3841,Z919,Z919⟩,Z1567,(R Z2271 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3300,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3949,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u42 Z1704 42),Z2401⟩,⟨⟨Z563,Z3471,Z563,Z563⟩,⟨Z1212,Z4026,Z1212,Z1212⟩,Z1866,(R u50 Z2544 50)⟩,⟨⟨(R u71 Z717 71),Z3658,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4127,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2035,Z2742⟩⟩,⟨⟨⟨Z164,Z2910,Z164,Z164⟩,⟨Z949,Z3885,Z949,Z949⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3318,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1097 70),Z3969,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2425⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4045 u60 60),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1904 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z755,Z3718,Z755,Z755⟩,⟨(R u26 Z1487 26),Z4145,(R u26 Z1487 26),(R u26 Z1487 26)⟩,(R u42 Z2132 42),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3158,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z3911,Z983,Z983⟩,Z1620,Z2345⟩,⟨⟨Z495,Z3352,Z495,Z495⟩,⟨(R u71 Z1144 71),Z3987,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3577,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u26 Z1378 26),Z4078,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u70 Z1949 70),(R u50 Z2651 50)⟩,⟨⟨(R u1 Z795 1),Z3761,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1522,Z4167,Z1522,Z1522⟩,(R (R Z2196 u41 41) u59 59),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z895 u90 90) u114 114),Z3825,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1549,Z2241⟩,⟨⟨(R u71 Z303 71),(R Z3261 u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3935,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),Z2386⟩,⟨⟨Z534,Z3433,Z534,Z534⟩,⟨Z1189,Z4011,Z1189,Z1189⟩,Z1839,Z2485⟩,⟨⟨Z686,Z3620,Z686,Z686⟩,⟨(R Z1423 u90 90),Z4103,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u71 Z2003 71),(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2892,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3868,Z926,Z926⟩,Z1572,Z2280⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3304,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3953,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1742 u114 114),Z2411⟩,⟨⟨Z574,Z3486,Z574,Z574⟩,⟨(R u26 Z1283 26),Z4030,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R Z1876 u5 5),(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨(R u71 Z726 71),Z3666,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1468,Z4131,Z1468,Z1468⟩,Z2042,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z190,(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122),Z190,Z190⟩,⟨Z965,Z3897,Z965,Z965⟩,Z1595,(R u42 Z2330 42)⟩,⟨⟨Z448,Z3322,Z448,Z448⟩,⟨(R u7 Z1113 7),(R Z3973 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1772,Z2433⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,⟨Z1353,Z4064,Z1353,Z1353⟩,(R u54 (R u6 Z1915 6) 54),Z2627⟩,⟨⟨Z763,Z3724,Z763,Z763⟩,⟨(R u26 Z1493 26),(R Z4155 u60 60),(R u26 Z1493 26),(R u26 Z1493 26)⟩,(R (R u42 (R Z2141 u41 41) 42) u58 58),(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3203 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3915,Z992,Z992⟩,Z1624,Z2357⟩,⟨⟨Z503,Z3373,Z503,Z503⟩,⟨(R u71 Z1152 71),Z3991,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,Z2464⟩,⟨⟨(R u6 Z648 6),Z3586,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u26 Z1386 26),Z4084,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u7 Z1965 7),(R u50 Z2659 50)⟩,⟨⟨(R u1 Z808 1),Z3776,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1530 u90 90),Z2214,Z2832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z285 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3922,Z1000,Z1000⟩,Z1633,Z2369⟩,⟨⟨Z512,Z3382,Z512,Z512⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,Z1820,Z2471⟩,⟨⟨(R u70 Z661 70),Z3598,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1406,Z4089,Z1406,Z1406⟩,(R u7 Z1976 7),Z2679⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2857,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3830,Z902,Z902⟩,Z1559,Z2258⟩,⟨⟨(R u71 Z312 71),Z3293,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3940,Z1037,Z1037⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨Z551,Z3441,Z551,Z551⟩,⟨Z1196,Z4017,Z1196,Z1196⟩,Z1847,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 Z697 7),Z3644,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1430,Z4109,Z1430,Z1430⟩,Z2019,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3878,Z935,Z935⟩,Z1579,Z2304⟩,⟨⟨(R u65 Z396 65),Z3309,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3960,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2416⟩,⟨⟨Z579,Z3508,Z579,Z579⟩,⟨(R (R u26 Z1295 26) u58 58),Z4036,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z1886,Z2594⟩,⟨⟨Z735,Z3707,Z735,Z735⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4137 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2051,(R u54 (R u50 Z2759 50) 54)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 Z3093 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z975,Z3902,Z975,Z975⟩,(R Z1612 u64 64),(R u42 Z2335 42)⟩,⟨⟨Z478,Z3331,Z478,Z478⟩,⟨(R u7 Z1124 7),Z3978,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2439⟩,⟨⟨Z625,Z3566,Z625,Z625⟩,⟨(R (R Z1371 u89 89) u123 123),Z4071,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2643 u113 113)⟩,⟨⟨Z781,Z3743,Z781,Z781⟩,⟨(R u26 Z1500 26),Z4160,(R u26 Z1500 26),(R u26 Z1500 26)⟩,Z2179,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 (R u26 Z854 26) 50),Z3791,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1540,(R u42 Z2227 42)⟩,⟨⟨(R u7 Z294 7),Z3245,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z3928,Z1004,Z1004⟩,Z1637,(R Z2378 u106 106)⟩,⟨⟨Z521,Z3388,Z521,Z521⟩,⟨Z1174,Z4004,Z1174,Z1174⟩,Z1828,Z2476⟩,⟨⟨(R u70 Z670 70),Z3611,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1410,Z4094,Z1410,Z1410⟩,(R u71 Z1991 71),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z2862 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3837,Z911,Z911⟩,Z1564,Z2268⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3297,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3944,Z1045,Z1045⟩,(R u50 Z1696 50),Z2396⟩,⟨⟨Z560,Z3454,Z560,Z560⟩,⟨Z1204,Z4022,Z1204,Z1204⟩,Z1851,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z704 7),Z3653,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4123,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2028,Z2712⟩⟩,⟨⟨⟨Z161,(R Z2907 u118 118),Z161,Z161⟩,⟨Z945,Z3882,Z945,Z945⟩,Z1584,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z421,Z3315,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3964,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2421⟩,⟨⟨Z596,Z3514,Z596,Z596⟩,⟨Z1339,Z4042,Z1339,Z1339⟩,Z1895,(R Z2615 u59 59)⟩,⟨⟨Z749,Z3713,Z749,Z749⟩,⟨Z1484,Z4142,Z1484,Z1484⟩,Z2061,(R u54 (R u50 Z2764 50) 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3097,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3906,Z979,Z979⟩,Z1616,(R u42 Z2341 42)⟩,⟨⟨Z487,Z3339,Z487,Z487⟩,⟨(R u7 Z1130 7),Z3982,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2457⟩,⟨⟨Z633,Z3572,Z633,Z633⟩,⟨Z1375,Z4075,Z1375,Z1375⟩,(R u70 Z1940 70),Z2647⟩,⟨⟨Z789,Z3758,Z789,Z789⟩,⟨Z1511,Z4164,Z1511,Z1511⟩,(R (R Z2193 u41 41) u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2846,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 (R u26 Z863 26) 50),Z3817,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1545,(R u42 Z2234 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3932,Z1019,Z1019⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z527,Z3425,Z527,Z527⟩,⟨Z1184,Z4008,Z1184,Z1184⟩,Z1833,Z2482⟩,⟨⟨(R u70 Z677 70),Z3616,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1420,(R Z4099 u60 60),Z1420,Z1420⟩,(R u71 Z1999 71),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3854,Z921,Z921⟩,Z1569,(R Z2273 u106 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3301,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3950,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u50 (R u42 Z1707 42) 50),Z2404⟩,⟨⟨Z569,Z3472,Z569,Z569⟩,⟨Z1213,Z4027,Z1213,Z1213⟩,Z1869,(R u50 Z2545 50)⟩,⟨⟨(R u71 Z720 71),Z3660,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,Z4128,Z1456,Z1456⟩,Z2038,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z187,(R Z2911 u118 118),Z187,Z187⟩,⟨Z950,Z3886,Z950,Z950⟩,Z1589,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u26 Z433 26),Z3319,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2427⟩,⟨⟨Z609,Z3521,Z609,Z609⟩,⟨(R (R Z1346 u25 25) u59 59),Z4046,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1905,(R Z2619 u59 59)⟩,⟨⟨Z758,Z3719,Z758,Z758⟩,⟨(R u26 Z1488 26),Z4146,(R u26 Z1488 26),(R u26 Z1488 26)⟩,(R u42 Z2135 42),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3912,Z984,Z984⟩,Z1621,(R u42 Z2346 42)⟩,⟨⟨Z496,Z3353,Z496,Z496⟩,⟨(R u71 Z1146 71),Z3988,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1797,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3578,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1380,Z4080,Z1380,Z1380⟩,(R Z1952 u118 118),Z2653⟩,⟨⟨(R u1 Z798 1),Z3762,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,Z2201,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2853,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z896 u90 90) u114 114),Z3826,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1550,Z2254⟩,⟨⟨(R u71 Z308 71),(R Z3262 u123 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z3936,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1659 1),Z2387⟩,⟨⟨Z537,Z3434,Z537,Z537⟩,⟨Z1190,Z4012,Z1190,Z1190⟩,Z1841,Z2486⟩,⟨⟨(R u7 Z688 7),Z3621,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1424 u90 90),Z4104,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R u71 Z2004 71),(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2893,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3873,Z928,Z928⟩,Z1573,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z368,Z3305,Z368,Z368⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3954,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R (R Z1743 u106 106) u114 114),Z2412⟩,⟨⟨Z575,Z3498,Z575,Z575⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),Z4031,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R u26 (R Z1291 u25 25) 26) u58 58)⟩,Z1880,(R u54 (R u50 Z2554 50) 54)⟩,⟨⟨(R u71 Z727 71),Z3670,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4132,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2043,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3089 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z966,Z3898,Z966,Z966⟩,Z1608,Z2331⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3323,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),(R Z3974 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,Z2434⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,⟨Z1354,Z4065,Z1354,Z1354⟩,(R u6 Z1918 6),Z2630⟩,⟨⟨Z771,Z3733,Z771,Z771⟩,⟨(R u26 Z1494 26),Z4156,(R u26 Z1494 26),(R u26 Z1494 26)⟩,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3208 u118 118) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z3916,Z994,Z994⟩,Z1625,Z2358⟩,⟨⟨Z504,Z3375,Z504,Z504⟩,⟨(R u71 Z1153 71),Z3992,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1801,Z2465⟩,⟨⟨(R u6 Z650 6),Z3589,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u26 Z1387 26),Z4085,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u7 Z1967 7),(R u50 Z2660 50)⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1532 u90 90),(R (R Z2217 u105 105) u123 123),Z2833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2178986 ok2178986)
