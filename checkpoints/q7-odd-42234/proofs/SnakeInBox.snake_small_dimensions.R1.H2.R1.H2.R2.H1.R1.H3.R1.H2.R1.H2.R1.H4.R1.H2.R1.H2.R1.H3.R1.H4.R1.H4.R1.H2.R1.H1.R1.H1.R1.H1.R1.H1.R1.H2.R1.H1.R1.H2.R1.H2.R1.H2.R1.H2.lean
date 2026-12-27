import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2314427 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14228570196) (lf 548871) (lf 548871)) (lf 12819226795) (lf 1135028616763703500) (lf 3244301)) (node (lf 1695903) (lf 140200551833759) (lf 1071984270166769830) (lf 3178833)) (node (lf 981886983818403986) (lf 972891882010476680) (lf 139104396091621) (lf 3375485)) (node (lf 127004935774371) (lf 1745043) (lf 141303956054201) (lf 14630469639))) (node (node (node (lf 565253) (lf 16912957564) (lf 565253) (lf 565253)) (lf 303125) (lf 69825364451415) (lf 3408153)) (node (lf 1269907) (lf 13356277955) (lf 136904835916005) (lf 3359067)) (node (lf 2214846491) (lf 5167996997) (lf 13503521126143398363182) (lf 1089543)) (node (lf 10920940892388331913224) (lf 14832803989) (lf 139104127525053) (lf 11274616849))) (node (node (node (lf 9740061023700435124228) (lf 139652339056726) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 105016045559979) (lf 6376005665) (lf 3506473)) (node (lf 118209782161559) (lf 125908377182403) (lf 136905372803241) (lf 3506533)) (node (lf 12819095703) (lf 5436465227) (lf 1974385) (lf 14362001413)) (node (lf 12550791339) (lf 136903762043093) (lf 140754603065566) (lf 16107044881))) (node (node (node (lf 1417373) (lf 136355548954736) (lf 1417373) (lf 1417373)) (lf 139100906021037) (lf 129757943210180) (lf 3473729)) (node (lf 7969714099905612644488) (lf 15503909063) (lf 68727060930637) (lf 3408241)) (node (lf 1351717) (lf 14966972615) (lf 141303419347153) (lf 139271)) (node (lf 12684992677) (lf 122610379350219) (lf 3227907) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 15436529766) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 1135028616360984732) (lf 3162383)) (node (lf 139273) (lf 4228358193) (lf 62129454243941) (lf 3375445)) (node (lf 1946378261) (lf 1044953874766004360) (lf 139104396091565) (lf 3473789)) (node (lf 100617059360931) (lf 1794243) (lf 140754200232120) (lf 15435874311))) (node (node (node (lf 1613957) (lf 125358553464916) (lf 1613957) (lf 1613957)) (lf 104465954168998) (lf 69825364418639) (lf 3522841)) (node (lf 5704458261) (lf 1630403) (lf 16175145191) (lf 3318163)) (node (lf 2080595991) (lf 7315497029) (lf 16175194287) (lf 1089553)) (node (lf 128105521160359) (lf 990910679573102740) (lf 139104060407996) (lf 1523729))) (node (node (node (lf 368657) (lf 136354072559706) (lf 368657) (lf 368657)) (lf 104466222637210) (lf 193520355377184) (lf 3391797)) (node (lf 7895918115861830975622) (lf 125908377247941) (lf 16040960203) (lf 3424615)) (node (lf 1318945) (lf 5302214727) (lf 62129722499121) (lf 15301640197)) (node (lf 3288703013) (lf 16711885013) (lf 141304359002361) (lf 16912449553))) (node (node (node (lf 253969) (lf 139654620758136) (lf 253969) (lf 253969)) (lf 138551150198940) (lf 1062977070777794724) (lf 3178821)) (node (lf 1269787) (lf 8486466157489704943750) (lf 13429734148748914294828) (lf 3506545)) (node (lf 6778363941) (lf 1712209) (lf 8892402629997261095088) (lf 10200743943)) (node (lf 1433647) (lf 121510733373595) (lf 3416479) (lf 12215189544)))) (node (node (node (node (lf 1335443) (lf 17047142526) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 8523604059) (lf 3293455)) (node (lf 1187977) (lf 175926021685280) (lf 62129454243881) (lf 3490133)) (node (lf 10478020867438799962132) (lf 13758980291) (lf 1957999) (lf 3383707)) (node (lf 6715398561535624495238) (lf 22817710148) (lf 25502392428) (lf 16643981319))) (node (node (node (lf 319495) (lf 138552693194836) (lf 319495) (lf 319495)) (lf 104465886920854) (lf 140202699612319) (lf 3277083)) (node (lf 954848892909928580) (lf 55530505150531) (lf 15638257833) (lf 3473761)) (node (lf 6375596055) (lf 15906480331) (lf 17114718439) (lf 11274616837)) (node (lf 8560118005452542083208) (lf 188022797295638) (lf 210015244632158) (lf 14362001425))) (node (node (node (lf 630829) (lf 131956697071716) (lf 630829) (lf 630829)) (lf 1548349) (lf 1603340847951945796) (lf 3522869)) (node (lf 13745439023113) (lf 56630687948871) (lf 15973843114) (lf 3309929)) (node (lf 270361) (lf 7449862223) (lf 13577312605488510795824) (lf 16107044869)) (node (lf 7315365933) (lf 1117012018962530456) (lf 141304291885304) (lf 92369177608216))) (node (node (lf 9961593105864873607174) (lf 8523341855) (lf 1612349146718330918) (lf 3211591)) (node (lf 102815008792731) (lf 15637995657) (lf 16980517101) (lf 3408249)) (node (lf 774711505958748292) (lf 12396716465226540220432) (lf 2039929) (lf 1490951)) (node (lf 4228243495) (lf 999920078253801626) (lf 3547567) (lf 119858042454056)))) (node (node (node (node (lf 1089541) (lf 15302344804) (lf 1089541) (lf 1089541)) (lf 797232803100295312) (lf 6376054815) (lf 3227927)) (node (lf 10134659219) (lf 1597507) (lf 66527500738601) (lf 3424599)) (node (lf 12684894365) (lf 14698504387) (lf 69826572574799) (lf 3506559)) (node (lf 10920688686960707141640) (lf 186922681532436) (lf 208915598770236) (lf 17046683655))) (node (node (node (lf 1368199) (lf 126458199326806) (lf 1368199) (lf 1368199)) (lf 136901614182553) (lf 1004422578034032798) (lf 3375401)) (node (lf 1252047977422446598) (lf 11953940561512599404548) (lf 16712016101) (lf 3375461)) (node (lf 14966595743) (lf 14832738501) (lf 17114718383) (lf 1523717)) (node (lf 11611234467) (lf 14967038103) (lf 141304358887647) (lf 15301640209))) (node (node (node (lf 1679505) (lf 131956831289446) (lf 1679505) (lf 1679505)) (lf 8389107757) (lf 13134568226422339960868) (lf 3350935)) (node (lf 1261025489527668744) (lf 14430036163) (lf 1941613) (lf 3285391)) (node (lf 11208532131) (lf 16040730831) (lf 132507192107217) (lf 16912449541)) (node (lf 15906218155) (lf 190221820583962) (lf 3162371) (lf 117657945423896))) (node (node (lf 1302663) (lf 140200551866551) (lf 1612349146650951718) (lf 3195211)) (node (lf 120409073901723) (lf 14564237449) (lf 15906676941) (lf 3506553)) (node (lf 56628003282983) (lf 1080978823360118928) (lf 25233924200) (lf 14227767303)) (node (lf 11879702695) (lf 139103053766861) (lf 3227913) (lf 136350717116456))))) (node (node (node (node (node (lf 141841429217284) (lf 14362787926) (lf 141841429217284) (lf 141841429217284)) (lf 16040452267) (lf 995415378645057692) (lf 3260685)) (node (lf 1695919) (lf 860289795624386718) (lf 127558852591782) (lf 3211601)) (node (lf 981886983952621714) (lf 1044949476048404616) (lf 132507057823949) (lf 3391869)) (node (lf 100617059377319) (lf 1794263) (lf 136904835801273) (lf 14630838362))) (node (node (node (lf 1122437) (lf 17047175294) (lf 1122437) (lf 1122437)) (lf 169328817504276) (lf 52232909938719) (lf 3424537)) (node (lf 1220629) (lf 13624713411) (lf 15638257893) (lf 3391835)) (node (lf 2214846487) (lf 7315497035) (lf 16175194343) (lf 1106053)) (node (lf 101716168335525) (lf 14295802005) (lf 140754468831452) (lf 11275477032))) (node (node (node (lf 11342651529) (lf 125358956118106) (lf 11342651529) (lf 11342651529)) (lf 105016045559963) (lf 23623090256) (lf 3522857)) (node (lf 100615985488019) (lf 14295867589) (lf 16175145129) (lf 3539301)) (node (lf 14966579351) (lf 5436465223) (lf 62129856946257) (lf 14362386518)) (node (lf 12550758563) (lf 16711885015) (lf 140754603065534) (lf 16107315312))) (node (node (node (lf 1679517) (lf 138554572243056) (lf 1679517) (lf 1679517)) (lf 139100906021021) (lf 129757943210148) (lf 3506497)) (node (lf 7969822186296669536392) (lf 127007486173379) (lf 68727060930605) (lf 3441009)) (node (lf 3020234789) (lf 16040714439) (lf 141303419314385) (lf 1187847)) (node (lf 15906218149) (lf 122610379350171) (lf 3260675) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 16107618416) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 1826911) (lf 3211535)) (node (lf 270353) (lf 4228358177) (lf 66527500755045) (lf 3391829)) (node (lf 4093878299) (lf 1663051) (lf 139104127590605) (lf 3506557)) (node (lf 127005338427555) (lf 1794195) (lf 136904768684216) (lf 15436144742))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 104465954168982) (lf 69825364418591) (lf 3162395)) (node (lf 5704491029) (lf 1663171) (lf 132506789404841) (lf 3375457)) (node (lf 4228112411) (lf 14027432139) (lf 140203907735783) (lf 1187973)) (node (lf 128105521160357) (lf 1761367) (lf 1153060608667254972) (lf 1523857))) (node (node (node (lf 630801) (lf 138553095848026) (lf 630801) (lf 630801)) (lf 855787295844155546) (lf 23622975520) (lf 3424565)) (node (lf 7896026205551422750854) (lf 8412670172895966150788) (lf 16040960171) (lf 3457383)) (node (lf 270367) (lf 7449731147) (lf 62129454063665) (lf 15301910628)) (node (lf 7315267629) (lf 14564368537) (lf 141304359002353) (lf 16912621692))) (node (node (node (lf 385041) (lf 139654889193596) (lf 385041) (lf 385041)) (lf 138551150084252) (lf 1892455) (lf 3195205)) (node (lf 155033153011739) (lf 14564253893) (lf 13429788193594314162220) (lf 3539313)) (node (lf 125905424130211) (lf 5436465229) (lf 9445818464107209818288) (lf 10201653272)) (node (lf 3288719399) (lf 14967070923) (lf 3449251) (lf 12483625000)))) (node (node (node (node (lf 1597587) (lf 14228602964) (lf 1597587) (lf 1597587)) (lf 7583703085) (lf 6376087583) (lf 3326223)) (node (lf 1319057) (lf 1441185969645944864) (lf 66527500754985) (lf 3539285)) (node (lf 12684861595) (lf 14698520779) (lf 69826572574823) (lf 3408255)) (node (lf 8486285992611741450374) (lf 22817710100) (lf 208915598770236) (lf 16644104312))) (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (lf 101717107875993) (lf 140202699579599) (lf 3440925)) (node (lf 1237015) (lf 55531042021443) (lf 136905372803301) (lf 3490145)) (node (lf 6375858207) (lf 14027432133) (lf 16040911055) (lf 11275378728)) (node (lf 8560118009301034123400) (lf 188022327394326) (lf 210015244632126) (lf 14362484822))) (node (node (node (lf 9887797121271134814212) (lf 136354743648356) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 499757) (lf 1603340847951945764) (lf 3162431)) (node (lf 1261025489527685140) (lf 12027664488512300269574) (lf 130857723052202) (lf 3178861)) (node (lf 88521290514576) (lf 14027448523) (lf 13577312605488242360368) (lf 16107217008)) (node (lf 11879686315) (lf 1794139) (lf 141304291885296) (lf 12215058456))) (node (node (lf 1302673) (lf 1432213954964602910) (lf 13208364209916567142438) (lf 3227975)) (node (lf 102814874558611) (lf 14564335813) (lf 16175177933) (lf 3424633)) (node (lf 1026915284114751620) (lf 14027448525) (lf 25233924200) (lf 1491079)) (node (lf 7449468967) (lf 121510733455565) (lf 3383707) (lf 125355600674856)))) (node (node (node (node (lf 73733) (lf 15436562534) (lf 73733) (lf 73733)) (lf 1080961229026328720) (lf 8523604047) (lf 3277079)) (node (lf 1220755) (lf 4765294659) (lf 66528037642281) (lf 3473751)) (node (lf 14832607389) (lf 981897982156300482) (lf 69826572574767) (lf 3539327)) (node (lf 10920940892388331929636) (lf 14564368581) (lf 141304224653533) (lf 17046757502))) (node (node (node (lf 1630343) (lf 131955757547606) (lf 1630343) (lf 1630343)) (lf 101717040758936) (lf 1144036915530088606) (lf 3408169)) (node (lf 100615582834835) (lf 13758931139) (lf 136904835899561) (lf 3391845)) (node (lf 10671579287) (lf 15906611405) (lf 140203773452495) (lf 1523845)) (node (lf 12550774955) (lf 122609976533143) (lf 141304358887615) (lf 15302008932))) (node (node (node (lf 1286277) (lf 136354877866086) (lf 1286277) (lf 1286277)) (lf 8389107741) (lf 130307766132933) (lf 3375425)) (node (lf 119307817394327) (lf 15503777987) (lf 68727060930661) (lf 3309935)) (node (lf 11476967587) (lf 13893198023) (lf 141303419363561) (lf 16912523388)) (node (lf 11879686309) (lf 190221619118106) (lf 3187075) (lf 119856968712216))) (node (node (lf 1433735) (lf 140200551866543) (lf 131407143297191) (lf 3244363)) (node (lf 120409073868947) (lf 15637979273) (lf 15906676909) (lf 3539321)) (node (lf 1324083581899038726) (lf 1761493) (lf 25233924200) (lf 14228185172)) (node (lf 12819243183) (lf 139103053766813) (lf 3293449) (lf 138549740404776))))) (node (node (node (node (node (lf 1204357) (lf 14631223386) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 1135028616763703452) (lf 3293453)) (node (lf 927837191354318982) (lf 1144019321196232862) (lf 130857387475110) (lf 3260753)) (node (lf 1286173) (lf 1044953874094915720) (lf 132507057823917) (lf 3416479)) (node (lf 127005338443943) (lf 1761475) (lf 140754200363224) (lf 15301640199))) (node (node (node (lf 1220741) (lf 117661971955796) (lf 1220741) (lf 1220741)) (lf 105015777091751) (lf 69825364451407) (lf 3473689)) (node (lf 1946361877) (lf 1614019) (lf 128108608659625) (lf 3440987)) (node (lf 4228128799) (lf 5436448837) (lf 17114734831) (lf 139269)) (node (lf 128104447402149) (lf 121510599237829) (lf 140754468831420) (lf 1490961))) (node (node (node (lf 6198790635083801870468) (lf 126458467762266) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 105015911211163) (lf 23623090208) (lf 3211569)) (node (lf 118209782145171) (lf 15369609413) (lf 16712016041) (lf 3359079)) (node (lf 14966841503) (lf 6376005711) (lf 62129856946225) (lf 14630469637)) (node (lf 837765199746654370) (lf 14564384921) (lf 140754602934462) (lf 16643981329))) (node (node (node (lf 1679533) (lf 139654083887216) (lf 1679533) (lf 1679533)) (lf 103916332482716) (lf 127558718357668) (lf 3522881)) (node (lf 7969822190145161576584) (lf 127008023044291) (lf 68726792429645) (lf 3457393)) (node (lf 55528357437477) (lf 16040845519) (lf 9445818464107210014928) (lf 1105937)) (node (lf 15906349229) (lf 14832853195) (lf 3326211) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 16644489336) (lf 1335431) (lf 1335431)) (lf 7583703087) (lf 6376087639) (lf 3244303)) (node (lf 401425) (lf 4228259873) (lf 57731273498665) (lf 3424597)) (node (lf 4093911069) (lf 1486230763086635074) (lf 139104127590573) (lf 3539325)) (node (lf 127005875298467) (lf 981902380739608722) (lf 1153058409375531192) (lf 16107044871))) (node (node (node (lf 73735) (lf 131955623329876) (lf 73735) (lf 73735)) (lf 101167352037526) (lf 140202699612375) (lf 3195163)) (node (lf 117108525703317) (lf 1613893) (lf 16712016103) (lf 3408225)) (node (lf 6375596059) (lf 13758980293) (lf 140203907735759) (lf 10200743941)) (node (lf 6789194545579406164104) (lf 52232641372183) (lf 2089087) (lf 14227767313))) (node (node (node (lf 237573) (lf 139652607492186) (lf 237573) (lf 237573)) (lf 103366643761306) (lf 1876069) (lf 3473717)) (node (lf 1253401) (lf 1630279) (lf 15906463915) (lf 3506535)) (node (lf 2214830105) (lf 6375989319) (lf 13577312605488510992464) (lf 15435874309)) (node (lf 4094009381) (lf 136903762026649) (lf 141304358969585) (lf 17046683665))) (node (node (lf 647185) (lf 1564735) (lf 61029808136231) (lf 3342661)) (node (lf 1270064574955225115) (lf 15637995717) (lf 13429788191944442740780) (lf 3252619)) (node (lf 125905692565667) (lf 7583965263) (lf 9445818464106941382832) (lf 11274616839)) (node (lf 4228259887) (lf 14967070875) (lf 3482023) (lf 116559507521576)))) (node (node (node (node (lf 1597603) (lf 14362820694) (lf 1597603) (lf 1597603)) (lf 7583703081) (lf 6376054863) (lf 3162391)) (node (lf 1450129) (lf 175926021586976) (lf 66528037642341) (lf 3359063)) (node (lf 14832345243) (lf 13893198019) (lf 62129856897103) (lf 3441023)) (node (lf 8486322024707295297670) (lf 186922681532436) (lf 25502392380) (lf 16912449543))) (node (node (node (lf 1122439) (lf 119861129461846) (lf 1122439) (lf 1122439)) (lf 136901614297257) (lf 140202699579551) (lf 3522845)) (node (lf 47830836387863) (lf 55531042086981) (lf 16175145189) (lf 3514795)) (node (lf 10805829783) (lf 14832771277) (lf 16040911023) (lf 1490949)) (node (lf 8560118009301034107016) (lf 1540282755446259734) (lf 210015244501054) (lf 14630469649))) (node (node (node (lf 1286289) (lf 138553766936676) (lf 1286289) (lf 1286289)) (lf 499741) (lf 1603338648727093284) (lf 3277119)) (node (lf 1261021641035644936) (lf 12027736546106338197510) (lf 15839346858) (lf 3309933)) (node (lf 88521290481808) (lf 14027448519) (lf 13577312604388730732592) (lf 16643981317)) (node (lf 11611234469) (lf 190221820584010) (lf 141304291852528) (lf 12483493912))) (node (node (lf 1433745) (lf 105015911309487) (lf 1612345848116068390) (lf 3342663)) (node (lf 120409073885339) (lf 15638077637) (lf 16175177901) (lf 3449251)) (node (lf 1026915284316102788) (lf 16174948559) (lf 25233924200) (lf 1523719)) (node (lf 7449600047) (lf 139103053766869) (lf 3178761) (lf 126455112319016)))) (node (node (node (node (lf 172037) (lf 16107651184) (lf 172037) (lf 172037)) (lf 499749) (lf 8523603999) (lf 3326231)) (node (lf 10403111059) (lf 5033730115) (lf 13282196226605860028456) (lf 3490135)) (node (lf 8117414157133615939732) (lf 1679437) (lf 69826438291535) (lf 57349)) (node (lf 10920940888539839889416) (lf 14564368533) (lf 141304224653501) (lf 10200743953))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 136351858475176) (lf 1144036915530023070) (lf 3424553)) (node (lf 100615985504407) (lf 14295802051) (lf 15638241449) (lf 3424613)) (node (lf 12819095707) (lf 8707854109071898132676) (lf 140203773452463) (lf 14227767301)) (node (lf 102816082649251) (lf 999917878962077846) (lf 141304358756543) (lf 15435874321))) (node (node (node (lf 1417349) (lf 138553901154406) (lf 1417349) (lf 1417349)) (lf 8389107757) (lf 128108474179749) (lf 3408193)) (node (lf 119309428007063) (lf 14430101703) (lf 62129722662989) (lf 3342703)) (node (lf 11476983971) (lf 14966972619) (lf 141303419363537) (lf 17046683653)) (node (lf 12685025453) (lf 1558297154224209946) (lf 3195139) (lf 125354526933016))) (node (node (lf 1695879) (lf 140200551866527) (lf 130857454854342) (lf 3260747)) (node (lf 837756402579759250) (lf 14564335753) (lf 16980484301) (lf 3187075)) (node (lf 1324114368627269638) (lf 1794261) (lf 141303956185305) (lf 14362001415)) (node (lf 16040468655) (lf 139103053717709) (lf 3178765) (lf 139649252048936))))) (node (node (node (node (node (lf 1335429) (lf 15302312036) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 1135028616763637916) (lf 3326221)) (node (lf 1187857) (lf 1144019320927797406) (lf 1908841) (lf 3342673)) (node (lf 2214830107) (lf 1044953874766020744) (lf 139104396091597) (lf 3441021)) (node (lf 127005875314855) (lf 1761427) (lf 140754200363192) (lf 15301927012))) (node (node (node (lf 1351813) (lf 119860995244116) (lf 1351813) (lf 1351813)) (lf 105015642742935) (lf 69825364451359) (lf 3490073)) (node (lf 46731190542357) (lf 13624729795) (lf 136905372803303) (lf 3490139)) (node (lf 6375612447) (lf 7315529805) (lf 16175194319) (lf 1187845)) (node (lf 101716168335497) (lf 121510330671253) (lf 140754468700348) (lf 1491089))) (node (node (node (lf 237585) (lf 131956025983066) (lf 237585) (lf 237585)) (lf 104466222637226) (lf 193520355377184) (lf 3375413)) (node (lf 118209782210711) (lf 15369674949) (lf 9150666052579048063144) (lf 3408231)) (node (lf 8191210140627843104918) (lf 7449747535) (lf 62129856716849) (lf 14630821978)) (node (lf 1417261) (lf 136903762043033) (lf 140203706269886) (lf 16644186232))) (node (node (node (lf 918828892453732484) (lf 138555109113976) (lf 918828892453732484) (lf 918828892453732484)) (lf 138551150198956) (lf 129757741613220) (lf 3547567)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 68726792429613) (lf 3482023)) (node (lf 6778331173) (lf 8781650092566125297862) (lf 9445818464107210014896) (lf 1187975)) (node (lf 8707709976289488486564) (lf 14832853147) (lf 3350935) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 16912924796) (lf 1597575) (lf 1597575)) (lf 3288703017) (lf 6376087631) (lf 3260687)) (node (lf 663569) (lf 175926021685296) (lf 66528037642343) (lf 3473749)) (node (lf 4093878293) (lf 13893214411) (lf 9298240007367613317292) (lf 3359103)) (node (lf 127005875364007) (lf 1744981) (lf 2072701) (lf 16107233392))) (node (node (node (lf 188423) (lf 136353669906516) (lf 188423) (lf 188423)) (lf 855785096552431766) (lf 140202699612367) (lf 3244315)) (node (lf 954846693886673028) (lf 46734412128323) (lf 136904835915945) (lf 3440993)) (node (lf 4228112407) (lf 14832738507) (lf 140203907735727) (lf 10201636888)) (node (lf 8560081976655523119240) (lf 188022797295686) (lf 69826438225983) (lf 14228267092))) (node (node (node (lf 368669) (lf 126459138850916) (lf 368669) (lf 368669)) (lf 104466155389082) (lf 59930430971941) (lf 3506485)) (node (lf 18143619768341) (lf 56630687883331) (lf 15973843146) (lf 3539303)) (node (lf 270365) (lf 7449731143) (lf 13577312605488510992432) (lf 15436128358)) (node (lf 7315234853) (lf 16711884953) (lf 141304224751857) (lf 17046839422))) (node (node (lf 647175) (lf 8523341871) (lf 1612349146718330950) (lf 3162439)) (node (lf 155037179559963) (lf 14564335815) (lf 16175177957) (lf 3375481)) (node (lf 125905692598437) (lf 7583965261) (lf 9445818463007429755056) (lf 11275395112)) (node (lf 7449485359) (lf 14698504347) (lf 3514795) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 14631256154) (lf 873787397950718084) (lf 873787397950718084)) (lf 91882494582086001678942224) (lf 8523604055) (lf 3211543)) (node (lf 1712273) (lf 175925887369248) (lf 62129454227497) (lf 3408215)) (node (lf 10805813397) (lf 14698537163) (lf 62129856897071) (lf 3473791)) (node (lf 1384489) (lf 186922681532436) (lf 208915598770236) (lf 16912539772))) (node (node (node (lf 1237127) (lf 125358687682646) (lf 1237127) (lf 1237127)) (lf 136901614297241) (lf 1144036915530088654) (lf 3227943)) (node (lf 1252017190694215686) (lf 11953868503918561476612) (lf 132506789388457) (lf 3539297)) (node (lf 12819112095) (lf 15906513101) (lf 17114718415) (lf 1491077)) (node (lf 102815948431523) (lf 1540282755446259734) (lf 1720444884026638398) (lf 14630920282))) (node (node (node (lf 1417361) (lf 139653278580836) (lf 1417361) (lf 1417361)) (lf 1024061) (lf 1603340847750348836) (lf 3309887)) (node (lf 1261025489527685128) (lf 13893165251) (lf 15973564586) (lf 3342701)) (node (lf 88521156264080) (lf 14966989007) (lf 141303419363565) (lf 16644087928)) (node (lf 12684992683) (lf 1558297154224209946) (lf 141304157634800) (lf 116558433779736))) (node (node (lf 1695889) (lf 105015911309471) (lf 13208364209916567142438) (lf 3162443)) (node (lf 102815008776339) (lf 15638143173) (lf 16980484325) (lf 3473785)) (node (lf 1368103) (lf 16174948557) (lf 3080313) (lf 1523847)) (node (lf 11879702699) (lf 121510733455517) (lf 3211529) (lf 131952670539816)))) (node (node (node (node (lf 303109) (lf 16644522104) (lf 303109) (lf 303109)) (lf 499733) (lf 52232909938767) (lf 3375385)) (node (lf 1237139) (lf 5033746499) (lf 132506789404901) (lf 3539287)) (node (lf 1302559) (lf 5436448843) (lf 69826438291503) (lf 1105925)) (node (lf 10920940892388331929608) (lf 14832804037) (lf 141304224522429) (lf 10201735192))) (node (node (node (lf 9739988966106397196292) (lf 138552827412566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 136351858360472) (lf 1144036915261587614) (lf 3457321)) (node (lf 118208171548823) (lf 15369543875) (lf 16712081641) (lf 3457381)) (node (lf 14966579355) (lf 1695823) (lf 9372026984762097385646) (lf 14228168788)) (node (lf 11745452195) (lf 14564384981) (lf 140203773386943) (lf 15436226662))) (node (node (node (lf 1679493) (lf 139653412798566) (lf 1679493) (lf 1679493)) (lf 8389107741) (lf 130307497435301) (lf 3440961)) (node (lf 6789122479188201341064) (lf 15503843527) (lf 62129722662957) (lf 3375473)) (node (lf 93469629776035) (lf 16040714443) (lf 141303419347177) (lf 17046741118)) (node (lf 15906250925) (lf 14967087323) (lf 3219847) (lf 126454038577176))) (node (node (lf 1433759) (lf 140200551833775) (lf 130857454854310) (lf 3342667)) (node (lf 981871590655615122) (lf 1044953874766020804) (lf 16980484269) (lf 3219847)) (node (lf 100616656707747) (lf 1745091) (lf 141303956185273) (lf 14362402902)) (node (lf 11745452199) (lf 139103053717661) (lf 3195149) (lf 1523894))))))
set_option maxRecDepth 524288 in
private def p2314427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x263c37c4991892a1f0a4c7c8eb07251b6e03885210c221aa436d498d8556226c1f285a284d30a8c19682ca84cf09a403082669317169c2d283ff126126260c381b291930cdc1998460913722bc18d46bb86720b2a324c837091220e2313c3fb1135189616f847c8bdb189439889130bda008400f801d0aee232437887510bd2192435d822304a2095c3ac85a509b21404313497f8a4611f24b2c4a908fd1896489804d0e5a25fc026872d008602cc4b280e501c6045c39381530102189439a4965809a1cb4119873491db1a2c2f486ad0889233e0bf822c8c7f1c5449485728bdb244c2f6873d11e625922f6c5ed12261cd4059837b0e8215dc37785f30e1e1ce4115826d04f203b43ae46258166233a2f6c9130e6a0134396801f003a006c119873106f61d042bb88c90dde1bc437b87510be617a42f686950e1e192431f822304ae1d642e5875d082e03b42d888ed075e04bc137828909260d3c31248ed922602cc00f801b0aea1bbc37b85f30bda1c3c31f819d0e7205dc39a823104da09e4476498789b211824c2c18d0459260e206844492ff15dc37885e90d1625fa348c8e50de117be34885750bde1be24c0c1e100cd25fe48183cb0e7925f60bb847e9193007c00d849b042a23224bdc177045925e62c8897791be1c024bac3c70b1525ce24384b911a525c629288b292271d54026872d079e1cd44b8858b0166244c1164965804200744b248cf8e72233c1154971809a1cb411b873492df095c2ca496d91860eba4b5c6f50d31228645083ae92c71c4434a494d879e16224a2c3cf0b15244e0bb84870972244c4a68748924713042e948d392b61d22313c4570e91189646981988c2713c42d145eb89de118a1a3c345068d01360268755003a006c2bb86f90bde189c4b145e780e2179c3094547852a151c224404d8166248c02680b50bd60544010801d0036036430f86210be617a4350868b128a189412887590b4e0e6439e83f50e8a245e20683d88c4b095c4a245eb82a2006c00e80d90c4a17b431f86230bd61abc30f85f30e1e1cd400f894504ae1d642e785c90ea21d7420b85b5089216c4136826f05120db4289822b11a6245a4b4c68b0e0a1ab2491c7410042007400d815101b218842f4868b06f6248a4b3c5e912cb1a2c1cc496382a203624a6c94d12b5258628180668c8717c4321495f8a3a16c231ec6f50c7925760a282050509256e010801f08a9250e16384609263141c498404d82a2250c026495990f6192a4a1c26d01d2251412882490e7101364a1873502a204a4026495790f61a324aac51308dd2546289848908e101364a2804d12a21d724a9c18708fd254607482510e721c9613c8248809b006c00e80d90c3e17cc38786230bd6197c026829481db105c2da404d809a1c9438e85b50b6610a421081ef01d9253e010801f003616242c28235090e12fc25c87310ea21d2410a81a108aa2536499863a929710cc29d85c092930b8423e494791be1aaa4a2c01f003a006c06c8223126e18824a1c04d02521c7405c86170c5b177c31680ea92830814042493f8bd61aba49ec411088924ee25385849273106c2248347868e16c2489c01f0036121c2628912926f1c14324493591c216c2499c7050d7524c62848066925f1ad431348e390de144c471492d897e1612495c2c708c924a62f586f291c32384437462b8dfa18aa493c6f30dea197a492c5b506a216ca491c3990e79248612b829081db01c4076860b123f1bfc316491d89b61224229491b875e0d3c2d849198a3216c248bc23503321cc248ac2350455244e0ce8730922314dc2e0490f8bda18fa486c50d00cd242e29585c2921315e42ca89078de22416382870291630674458870e9207008400e839492030f0c2c248ff882216d247ec51108fd23ee2f988f98dde15da47bc5250b8119462f8865091eb1a2c479c5e911e31bc42bb48ef91c215da476c5b50eb923ae2f7869091d30e5435fc6bf0dce1a3a473c6910d6a193a472c7050d15238e2d988e18dde237e388870e91bb11bc46dc8bd0ddd236622a88d7915615e246ac6f30dea1b8a469c7250e3a01c40be860d0c6f1bb431b48d18a4611fa467c7270e3e09dc13a8084919b17cc377857891930684464863e91970b1c18448c98bda1bdc2bc48c789ee1692462c3c90b09230e34c86f50e29230617084828ce71bb4339441f883e0b441d748bf8a5615b245ec7110d8922ee08d8407065e0cec26a48af865e22ba45ac363116922e629e8363010922de0e184d6830306042578482916b082404248b38b9a1702458c7110c7122be19885a2915b14b42e585c091571aec38286f08d971b9c36548a984fa10d42e348a785661142452c5ed0d7d228645086948bbb177400148a38bd21a2c1c948a18be61a2244fc5f30d2a0eba446c00302d2223244ec38b0712005a44dc3f900cd22661318886912f134426b81e50662019a44ac60b0bff014c2ef85fe8bb31764001489386321352448c0ab111f000c446c0530bb21bf42fe488b892a114a444c6090dfa1a02443c4ff09fa019a442c4db1107095c2c94881800601c42ee86ff0c1521fe305807090fb164443dc5eb0e0d21e615184ce90ef0604241487585c221ce0c3848290e312542ba486f891e15ca436c86d10a6216c244886090db21b4427848f10a121b6245849510b1) (q (ReplayFast.packedGroup 6 0x297611987a694a717643404a378722281e35f845493a702cc1d949bf84f208c2465c5c90b8122fe2e68584913b12fc15e46f3842a155235ec0970122274a2d0c48908a1102610a855287cf041c204872b0ece22741f283e70f56070c26a85a104991a661e488ca8d1b1bd434646958b92290a332c6f50d79188e37a86228c5b08ec2c5460b821a11122cdc10707061eca1efc3df146e17121d2c1510152034a083c05500b2100c52987bb074a1edc04b8093012219943e381070f8612541bd87b3081a15cc52386ef0f3e1c4434a83af140e0ec2083ca6d0cca1f1c53583df137e1a643e787b70ec6021c206859b090e285c2b986f10de61bbc38286f50e221a8c35787150d2a0f541ec84450b6a0ec41a58129020e07d4038862d0c151a662e5852b0b81166e53587b7081a26fc1d280970122166c45f85110f9e16c438a86f50d320ebc166830693f70ebc23789f78d961a6a15ec09701221d9c03b830706120af417448cd919a1b124dfc7bf137e19943e38a530f76122c53587b70b3e172c3e7841114ba27ae31f85b4937f19943e387bf14a61eec2458a6b0f6e27ac4df87ce93d710444de8a168ccb29ac52983a507be27dc33287cf0b8214942e085c50a22015c02a89eb09b2169413282790f4d27ae3e18585090e1eec26287a313d61bd437189ba93d713143d184870d7a27e2387ca570cc1199653587b7082227dc52983a50cca1f0c4de85b10e1e1c4435587a70b1208dc4f549bd812e02544de46658f6e10444fd82510f4e162411b82350f3e1e8c0a88215052e199433386b7088927ee3db84110f76169426c8a5d012e024453787bf0912144c4fd85b5059a1c5c37386e50a9e08543d184c5060d29be256858493ef27dc536c37b0f6527ee244895513d216d24fbca6b0f6e17243e784110b9e1f0c2cf83a514da1c54389870f0dea1c1438886990d46196c1ec80e913ee296c04b809301220c0418383a7098a1e8c10a82950afe039c4fd4a6d94ba03b2535c05500b2101a531ca630e0d29a604b809509b2148c2b44a5380aa0164529840694cf17a43784a658dea1bcc2bb4a638dea1a641d748cb8972232a530c5130f8527de13689f694bf0ab42f74a5d84da1eac4e282489197025c04888ca94b70b341d74a598aa6295e37386e494a713dc5294a5589461182529c05500b2100c02b872b058e118423384bd02e201dc02c801502b60c6c26a4a51896a250a527c501012e02542e784b30add293615683908bdf17bc1c8438d802200541c64a4b894a1182306c60d00e1237646e857294930c8418646778dfa19dc1864a438a6217021d2c7b700aa016420183cb074926f628889bc874b0e941e487c693eb148c4fa4a418a0226b24efc097012a121c4ef43a58f3e0e941df87b3081a290437a8a4291ef172c47b4a478de61bd43578a45881a2732521c6af1399290604b80910d321bcc1d782cd0af20c0a51fc6950e221aac4e64a3d928e111249fc151127e111251dc44b0d671ad43594a0781660b345034a39881a2772204c05900aa101c02c805506fa102251bca3704920f9c4e24907920e166251bc05700aa167c1354a358386093a504c4db08a10f8e29285d687bf1e9c50483df00b2015c02a826b0f561c941f1840694670b3405983b48e071ab42f4c5e90e0625ba518c4b90b09281e50380e0940b025c04a8a04945f09e42e148f391e61c0a516c4d90a4a15aa515c5e90e061642502c5250ad90f7e50283df00ee01cc1fa8438945321c426d887c944f22f43804a258e1e288e38886de8be71c3c2f9870112dd28864bb8594943f164450ec9770b61286e43e85749433144c49a4a178c7e16c250ac58b0b1212fc2e94a098f9e28243e5840b00ee01cc02b805504d6095c2ca87010be61c3c2da826d0f5610f41f1824894270544508c257141f11142ca8a0d920a1ab2505c0930122030411b80e494130f7c03b807307ea10f2503c3a7060128161bd83de9407150c2214a0181d20f624ffc26d0a9e14442e149fd8b9626fa145c28b088927ee0a8879e93f3059c22949f784921eaa2cdc097012a15b42cd856893eb025c04a85cf13e7129c2b649f18a2216c249fc93f0ae527be04b809105c212b41e1830693db0f0c2c549eb939a1e7a4f4c7150d931bd436448f591ea0e4a4f3c3d50b620c2c28884ce93cb0b3444f49e3879e27864e7879e8d1717a434588e893bf15b42b7852b0a021efc24587ba93bb05442bb8445127f24fc37949db84a216524ecc2ad13af059c22a49d5842a067a4e9c2cd060127463558444939f02a41c9868b0bd21ab44e6c1510889272e1d888fb91f61a524e4c5310b8515e6243857887bf016402a83df0805271e4b186ee938b01cc02a89c3814203fa4e0c0550e56026c058498d80ee263426749bf812e025429289bd89e215aa4ddc2150a9d26e604a8091046a26224dbc38b01f926d61668302936708d411648d791ae114a4d8c18d090926be0c68482935b172c2d249ab82a20a424d4c5cb0b4517c62f88664934f105c2d8487b90f61af24d2c095012208d40da49a3891615ca4d0c4d90b51267e0a882968bbf177c15985dc912b2254038499d81520e524cdc151089122fe04b80950b9622fa4ccc4b108f917f62fe805290fb21f437948e981520e4a2edc8e908a117662ed85d8932f15cc4cac0a91327) (ReplayFast.packedGroup 6 0x2c01c4b5389de2d3a5a8c4fb08cd2d3e24f8462969b13741b7854c968f059c579851f168d2d2e0b38458969313dc2334901897224025a3c45510fe0ca42ff4b4589d6014c36b4b43878216125a0c7bd0f12225259fc15101ad2cf60bc88809677119423081e302e12ce6060822a82fb05f40cf466f8cde19a259bc215133d0b0627b82c1151e168a160c50d0b4a07840eb846709a21354160835f113527962bb89e50ddd2cd626785a30b4a22bc5974b33855a05842324b3189ee168c2d2846106722cbe08d8402965b230c2d84b2b842a0a3a594c7130b612c9e27b8460964b128423e4b2387960bfa590c0cf08892c7e2438452963b0f3458dc2370b112c661e48a6e962f023c0458448962b08dc4a646798c6219e41864b13906e103442147b78f6e003c005800d0d412c4615c8b0f800619b233bc6770cd12c362bb883c961715dc4244b09846e161a583c4d90b4529ce019834914e52c1615a839096070c342f0867a9603209c206882495ff14c441c4afd8cce0c3257dcafb0822105c41a4afb908210344264af9886610d40074af786ae0d841834a8783862a7a4aac36f06da22523cdc13f01fd1e5e28280670592119a3c9c203040e057a3c7c18b09091e2e0e184f309a11e1e041835d09ae07640e24783895211f221dc027150d10de21d8081086d1dfe03e8079087d1dee0a180c88eef125c24d88528ee700ec01c84848a1f133c0ec850e8edf1344233874782b61d1a3b5c3c90ecf12b42c5476587921d6e25c858a83b3133c0ec84d68e8f07540b8472b82ca114a372c4470dca1552391c48912a9005e3a980168e3f1d0c38f47118e7e1c42382c7370e091bfe3ad86fe8dfb1d5c37e46ed8ebe1bb236cc72f0db11ad63a786b48d531d2c35446a78e661a9a351c73b0d451a863a386a0810b1cac042469d8e561a72342c7290d0900d6011803480571c84015465980321962022c023008900fe044803e80830224020403f805a00fa020c02d008102163918084801f003c042400d801a0212005c00b0109005e3c780168e3f1dfc00b47118ef6005a382c773002d1bfe3cb80168dfb1e4c00b46ed8f36005a36cc76b002d1ad63c580168d531e1c00b46a78ede005a351c777002d1a863c180168d3b1d9c00b46858eca005a03dc07b002d01e603c8016807700ec00b40398072005a01ac035002d00ae01580168cb31c7c00b407d80fa005a01bc037002d014e32c805280071964001461d8cb21872038c6a900e117ee35485fa8c071b6430145e58db217922f1c6d90bc519f636c86848cf31b6433e45e18dda178230cc6ed0c3117e637685f88ccf1bfc33c46538dfa194a30ac6fd0c2918d638286a28c671c4435041118cce0442314c6670c51184635a86a68c1f1ad434e41118c6a0442303c633022101c630880708c07183c03840538c0e014a300c60100a5179630180528007179400145e38bc6000a2f0c5e1000522761e4889c931b17244c6458d84721632548c03b15212bd62518a96958708e45614af3891a27e24efc5cb13bd22e601d88b8842f023410b40b9805e02e205bc02f016d05ee018817a82fb00c40be42d380660b4a16ac03305a90ae601082b8856f008415b403f803600fa1b8c08f06e1010600d804095e312e44f64a0b878e282a4dcc4af13711aee01486ba85d300ec1744379812e0de2057c025015d02c601280b08433025410c415581260552022c0350089055e0498156916b00ec45a40c9806e03220c8c0390321032e01b80ca8437025410d4175804e05d20a9c09302a5065601c8194832700e40c942cb80520b2a0b9c02702e505c6013817084d300a41344aef8976162a576c06504d52bae18b84d495d30b9c2424ae7862e133a572c3170a66133a571c31706cd241e48385768deb132c231464b8dea192a570c4f9099e0cb42304adf822a092227ac13f049113ce27984f500cd2b7644385a495b706ec12346098c1201c256cc36908912b5e0a4844a84bf097c2ca4ad5883a16d2302c0530d521812569c421075d1b9e26c84668dcb1b9437386b0954b2a942a64ad185c22662567c251048d19ae37f866a959b13142c3458d898a0f3c2c64acb8086037a564c53108fd2b1e0ae8246958b0b3423e4ac380860f3c0724ac18a62171a55fc1ff049d2af6288847c957713141e1858c91130dc444480709573104450b4ab78386091a55ac2bf08c1082e105817703592ace1568aaf859a2aba558c2ad155f0da41804aad8976161a511c4db154d1b1651186c4955713144f64aa9898a162a553c54f154b164c551c9050dc12a861628460953f093c1238113112d258627b84d08a0b14144b0466f8dfa19ba54ec18704512a6e24b89ba953306341184a9785be120a54ac7070d5e182c2ca4a93885616d24e1c247049a09dc4e14a9184ee22d2547c3ff07fa019a546c41508920d0c1d74a8b80c60194132495d846e030454580e505e225742c44a8b822e054c09bc137045525761de822b045a16f44ae4a898916236e2ba88db08e92a1e0148464950b05ac2314a838b9a24b24a0c03912812a06297827b0b8524b61e1892c94ff12cc2344a7d866a168a53dc281086a171253cc7930109182637e860894ef0f244244a758bae17024e9c0e1059a274a539c2d50ce2177637f85dc94e301c405b860f0db2186a535c26d0b8d))) (q (q (ReplayFast.packedGroup 6 0x28ba64ec2711129326e21085b4992b002400280070dfa325436c837b0e860df451c86a0993309b41154c9787d61d2c39b857b134612643a78a9d0e6504de20683b081b71cdc02d80db026e054a64ac05b004a008c1e581349927016c0128023079a04d25bbc737078e2dda648c40b0b892f5e39b8023004e12bc5eb4c4798d2311a647c22b0e6d323639b822d090a02cc16682e707661d0a645c187153a07ec0d64c698a6e10bc2e34125824a049c2da4c1b8a6212120fdc1fb04352ff60c9820718d12efe2e3855b0b89195613f828101090fae5df83ea887708140c943eb800e001400486550eae1bfc1f5875f1836005c21d8bfd090e12ec25086a70d6a32262898c7a87d719543ab8029004e0fac3a984b308c90fae64386550eae15041f54c7b842a095c55343eb8876128463d8737000a0fac1148231046e15fc2e283b90ef50fae004800700be064c041820703fe171c1f584d698f731ec39b4c8798fa1cda63dc2350976305262ac9050cb90fae1f5831a8cab00a401386550e9e128c2324c4d80b600141f6879a8dcf05dc11846558052009c3738009000e001462686a718aa15d437d85f10dee295c60d8017042a1ca43908c7b0a9e0a5c14785130a2a145c301c1250c0619541394c7b8012001c0028c7a990b064c1184c838ae21cdc0bb8c7d19031cdc114823118ff030411f4c7d84f21cea626c009000a001c6268c7b84ae31ea63cc1f103d60a3a626c009000a001c626801718f231ee5df86fe983700a40138c1a98f315dc378890517fa166263bc44b0a93152414b4c75985e1782639c5cf127507260e4828e98e309441244c1784aa053c60b4c6f869a11ba636c3c501c131ae2f4865c98d307fc2684c6784120a1a632c1c104f6093a631c257051d3186257858a98bf07041274c5d86f61c7a62dc3c9179d3166345862098af136c2cc4bcf80b6017c5e7837d080d31560148027090e1192629c6690bea00fc05482b698a313942c8425d84ba2eda627c577138f271c1d94c4d89de00a401384b708d1312e20885b507b209b407482489893276c1244c4783820212622c251120d310e20585c6983302cc0608c18821b0a54086828e98830c941c84c3f821e0e4a61ec14f187709541484c3984a60a3a61bc40d127d30d637c86b30dee295c2a9828d089530ce28c841b0b6130c60a5844497fb00a40138bfc985f0acc1c84c2d89862342615c1c109a130a65338576984f148c5b64c258aee1bf2611c2e10e9d308624c816711ad307e02d8025004604d260ec0b30292037a60dc4ef08cd30661d88742982f0a44532865e982b01740118027036206d40fc821a982708e42c44c11842a066a607c2150a262a9a5bbc02500462dda606c47d090614d40c84c0b82ce125c10a8be10cbe0a3a09ac0e701c604d40a94c0989e2133a5cfc0290046017c1828b9f0611283612b844b141a1662603c4db002d30161e78584980705a4600c0ab17ff0ad4159888e97fb136426d84670e952fee29c85c297f30f0c38f4bf789f613e403349f7876627dc23a4bf5897e0c225f9c2a906aa0ba25f8c2cf05a222024c0c5a50b46118c08d898097db07845f64bef85420ba25f6c11304d52fae12481d7049d2fa62a688d591aa15d25f3c2150936154a5f2c16717c12f8e54d89330dc12f86332845297bb09e4123497986420ada169c25d09ce164a144c4db0912144c4bc85b305a611bc36386c9120a1b8c2c982890a9d0b4e26d8bdf05a51b160198bdc85a7144c4bc85b1069a00cc2d986c50266122426d8bc10bce19d45ed834d0536105c169497989b625e25efca2b0dc12f762ff8bd897b7114445287090b211b16289848909b607c40f689510d8a153a5ecc34d026621fa5ebc187046a06c25eac4990ae92f4e006800f006d2f46212895e979f009401483a8979b12543f94bcb815203525e4c6290d3d13a630284e8978f1c0431983d4978b00b401887851787059c0ce4bc1811e02342a9490d8a1624325b2cb6502ce1ee25dfc02700522d225dec033005e0eca5ddc0530d0d2d2e15a84dd16952ee62708590976f138c2c946dd92d61a341d880cf0725148636e8520976b054414a4bb389be153a5d8c4f709462e542684baf8946250a5d6c4b912552eae1b783290a992ea625a84628eb70f3c3ad4ba78972118a5d2c37b06fa2bea4aac08f12a913a636a84e8974712b44a44767879e1d9a5d0c30908c20c1419b8b9f86aa0de25cec2c7173712d45ccc4ef08c12e5e233874709a92e563a38462972702ac1c94b9186de110a5c7c49f0a02118a593c2c7164d268612889a0971b0b541db4b8b831208a25c4c4a312912e1e27b85a8970b139c3954b839056144c4164761861a19fc029876100052e0618f844296ff123422a4b7d801a1a9a5bdc00d0df92de62bb87908c2b185405b404d803a006c02680d496ef0304071491b8852246a5bac34f075d2dce214896d12bd2d8620d8b6096e3169c2d2850d0c4d2dbe43f85df07212db6254894896d7105c1d84b6982ba07125b3c4f708c528c61e78a3096370f1c58d4b65811202340d041f383de07cc0cd42af8aee1bc447282ae96c718242fe82b507310abe304860d0bfa1784157839096c30d1c2214a0b8f4e1e7c50587b296bf0f0c5374b5d89ee168a5adc3cf14dd2d660dc84d096af053c2224b55801e) (ReplayFast.packedGroup 6 0x36e0048007000a1cdc01382351849009647280da8047001400480070e6e009c01182350dfa08cc36c80250e7e0fac3a5819713461bc447286f9125e24dc05483ad01b702a41f5874b0e5200641ca82b50566036c2fa85fd0082053406c43ad84a605a41114029881a0eba012c009000e001462e80050012001c1be86a1004e1cdc01182330db208d451c86fc804700140048007075a1c441be86a107d61d2c35380270e6e00940b382370db21cec3a1848d0e521c840148023003205442068757083e04dc1d780b5059a0b3c59e8bd707921abc182863d097e066c10a80168eaf00140048007075a1c441be86a10e761d0c2068737004e009411b8a3f0db10eb60048005000e1cdc0138025046e1b6439d874307d61d2c353848d01521d5c31086970d5a1b1c0a880d317ae0eb4205841708de1d7c2888c870b8d228e0598230804b0fac3a58009000e001439d87430dfa268c37b890f0de224cc0138025081a1a841be873f114608fa012c3eb0e96002400380050e761d0c37e89a30dde258c37c86b30052009401183af07620b340598ad90e22308c39783cb060203841b48ad698470024003800513ba1bf256cc009000a001c1f5874b0dfa268c37789630e761d0c1d782cd0df21acc37b890f0de224cc0148023071e228c36c83d102a22b641804bd7804e00a401183af08920b341b483010b060c0a55fc70712dd108e05a84230761228e1f5874b0012001c00286a7091a009c39b82370dfa268c61081670de2228c5bf4a6b841e05940cd473b87061cea451c7570566036c5eb475787d61d2c0b38933126e2bcc5bf822303a2095460a473b8e76001400480070d421cdc3ab826d04f21d7c00380050012009c39b8a6b046e0dec36c873f0152228c38988fe94d7001c002800907d61d2c37e89a30dde237c47f4757800a016c2358a6b01fe002400383eb0e961a9c24680270e6e2afc327893711d61bc42bd8757046e0dec36c88e90e7d2afe0048007000a1a9c01383eb0e961cdc0b38abf046e0dec36c873f015231c41114c1587d61d2c394801906522dde15980db0bf92afe235800719022afc0c94a6b8e6e001c03f80c7190925ee06382308cab10a44af40db8e4200642ec40278012001c0028b770dfa009c06d8017182a1a9c1f5874b092a15ec37b8a570df617c437789630e6e308c3af8a6b0e8631f416683b312f602cc3a7822b05be195263ec009000e001400b821507d61d2c24a80290046017c18183690aaa2f9c26c851106f21cdc02e800701060d5c1a985c709a609e40e24a6b8012001c0028017042a00a4011805f18fa0c0c1828369078a2f9c1bc86d90a222ed41ab8a6a98fb0fac3a587370012001c00282cd05ba0b8432a86b5045205dc5444c238012001c0028b770dfa009c06d8017182a1a9c1f5874b092a15ec37b8a570d96322c1668c7d0e46308c38f4c8b8052008c181836917ce1444289847d0e9d31f60048007000a2ddc37e80db002e0fac3a584950af61bdc36586ef12c61cdc166872307661d3c05982df0456307c39d4bf986d20c0a06dc0db0e75195632a873681b7009c01480230012001c00280db0e3e2fe460f837505ba0c0a5fcc009000e00145bb86fd19261cfc39b8c9704561be44978bf8983f1cdc13b82750109036e6498009000e00145bb86fd0aee1bbc4b180270e6e036c16683b312f602cc3a7822b045a063c16f82770109036e1d58737005200940118303060a0dd41e880db01be02cc05e8c1916d60214205875f0a5e09d42e3497b87d61d2c39b83b3151202cc4bd4c1d88420ec25fcc7370012001c00280b301820e9436c40278012001c0028b770dfa121c2bd86f7121e1bc449b893319261cfc013875317f2130c3994bf9890e0fac3a587290e4200240038019000a059c25486b515e62dfc15a82b30bb217845eb822304a609543004bd787d61d2c15982b502ce1ca4390801918a622440e581a0804f0024003800516ee1bf4243857b0dde258c37b890f07d61d2c39b8541004e1a9c2638167042a066c3518177045209dc13a80850a663232013c5410012001c0028b770dfa121c2bd86ef12c61bdc365873717ae1ad40138c8f04520fac3a58737000a05dc0c1847112a214443af85c70816050c60c808508661dea013c009000a001c2a08bd70d6a1bdc36583eb0e961cdc02e8023004e07ec0d6817712a231f43af4bd78e6e0174011802719152dde5eb8b770ebe1cdc649873f01520544643822b016631640694b77800e0014004873719261cfc5bb85890b0e307436c8bf9045608b426284ad08752fe60a880a90012001c00280b301a6187c4b18b6b17f130764a68b7796ee2f5e39783cf183d2dde5bb8743082e324c4e7873e96ef00240038005183a1bfc2e780170e6e324c39f83eb0e962ddc36c80a902a2326435786b70c461b242f880d3016608ac116826d02ee0a544a882150e9e2f5c3994c99801200140038b770db205440048007000a11142088c9587061a8260ec007000a0024649873f12de1c1c385868d12d61acc60e871f16ee23a436c4c1d804a008c20b88e916d6111460e872e992700240038005192a32843af8c930db20dec3a18151082e0df435084450e6e1abc355896b11be0ec464d80b3193132860048005000e325462d86ff0b920f242c44c5b8b1e316a64fc5cd0a4a)) (q (ReplayFast.packedGroup 6 0xdfc18d88b70d3932862da8c99825e0ec204cc0930122015407380e5013202c264bc2370b15324e3b180870e4e26061068980991f13bc3dd49f3812e025429589f2991b12842c34c8b850e05741274b75816a10ac1d8435186a22dd248dc96311be246a4c3c905130e0e421a2c34506a21532439c4a510e5321e10a89ff93fe0a3a642c215052d320e24d89ba9903254c3d14c7d87061eda2a2c54908910a4e2a2829298e3072c1474c5d846206a41154c5b81f60932626c4db0f85311e482825e987f15cc3e34bbb97760dc261bc68306e12f6e26d8bda984b16042be81b49847168c3e54c0398aa0a42516c097012a28b25fbc37f07021a72562ca6b0f45296e43f82590bfd279656283ae93b30ab42304987855a261c2c846bd89ee1f2a1d1c3a30d7a279424385730dde258c37889330f7e105c3dd80970122296c18084b10f46121c4ec49e5882e025c04889e5060d227e2bb889f0ddd1af61d187bf012e02442518307059a23ec20b83ae8747025c04884170d7a1bbc46f896307460ebc1668307096a1f0c486c5130b611af61d5857308d6025c0488077090e2fda1d1c4170f76268c37789630de22394601879f1832024c048890d07621af405983a30d21300e3dd89a30dde258c37888e51806306260fc0530bfe1a1c43f812506e2112260cc7af075e305652686bc9807268c377896311be122c3b1808700ea01cc393807706fa24341d887b7016a326c55c81f517e12fde1838bef06112fce15384ce97af13045e9c2350b0d10ee116843b04552f3e0e184d4869f105c2d883af069e0b525cfc8bd08dd2dde308871896e30e2c1c4870496ab0cec08d806695bb18d41ea83d90b6a0d2c09581f51101222620885730de21bbc37c8ab90bde18d446f86b3056a0f642da8b61088604ac0fa888895b309842d247378b4e168c131873695af199422a4185830a11fa54fc7a7001a002c0078704951f008400f8458950f11fc23e82db031a00ea51fc0ab16ae25a41c9477b813e1dea51cc79f001a003c00586d893f30dbc02f49e7845208b40a080c893bf0c245f983048137026c057499180ae015413c82649317277c4c8498184262252498c29b075d243603a807300ee0df41d7840d0f6d226603a807300ee0df461b87b6912f14c423e4005800a2f4a446c0051219221e0028bf68f2f001456e478b800a26023bfc00516e11dce0028b548ebf00143cb42c1800a0b023abc0050f151d4e0028a8680f7001403d474f800a1dfa03cc00500f100de002803680fb001403e4039800a00e201dc00500751d2e00287728e8700145474505800a141239fc005153d13ce00284f28e7700144c54737800a24c2313c0050c4d019e00280668e67001444b472f800a221a395c00511311ca608d811504951a9e60183928d4310842d846918796038222bc32d06350fae0ee821a844b136c22941d583aa07120b2c3790601049e21582710b6d017e20b844280bb0ad4159888c8047008c02f805b00b902161d9834d0761017e395888e80bb2cf443f819b039617fa02dc17903e611c2013c0b50762049c069402382ca223a00cc39502ce0acc1118c3f08a617840e886008013001401c80370e0a26fc35140078d220e52002c0050012001c39b80270d46008c3a78019044a307c29982df090900660028009000e0fac3a58737004e006439782330d4e08dc37e84990af61bc4351893300461d3c02e805f08ae1364572814900b602120a4c5351855016e39b80190e5e00240028007004e08dc37e83eb0e9608cc35384990af60e0c3a1805b0ebe1a8c37c86b3017a03e40a38149082e111222bc3eb0e9612644fc405f800a002400386a100b61d7c20883eb0e96002400380050e6e009c00c872f046e1bf402d875f04661a9c24c857b0de2308426c86a10dde237c31a89e680bb0014004800707d61d2c39b802700321cbc11986a7046e1bf424c857b00b61d7c37788df00be102c02e85b10a22308426c84cf06ba0c6a02ec40b0012001c0028737004e006439782370dfa0fac3a582330d4e059c24c857b0de224dc35186ef12c61bdc487893300ba0944111837d0e7e308422a8c1901563054118817714d50176626824880b7001400480070e6e1a8c011874f00ba016c13c84570ea614ac48585c70b9609ac5ee87250f3604fc39b8279188d115e0028009000e0fac3a58737004e006439782330d4e059c11b86fd093215ec35182790dde258c37b890f00461d3c10a819b02ee320c298848504621d0c2e382cd0166102c1da40258b96170a00cc0050012001c00c8711019a008c3a780250dfe115c4948c25000a002400387110e520f242568b9e8e530f24639445780321abc22b47218276032222bc0050012001c388837b0e860df452286a0829b04ec07f402580461d3c0138025029a083e3838882829b002400380051252316c61240db892e2f92012c58f07d61d2c39b84d909b61d4c29180250956254a012c5230e6e017411f84a712fe11fc0c782190ad20bbc5e7401981520fac3a58009000e001400c8253075a24dc32e86f101b61a9c107899e803302a41f5874b019a009c3948009000e00640028025032e059c11f88e90d1e1a4c45286510446094412a82570dfe05341f5874b08aa115c24b84d90ea6173c2d2414d856a2dda012c73301b61bc437c892f0049) (ReplayFast.packedGroup 6 0x1bbc52b8963010a0ec4205841902e61f3c4c687c307ce17042e2851104da2c1c5a6854f182e324a10bc16710e21bc4499845283db1a743e1405983da016412b87ca83db085c02c87cb044a07b445287090b3108960b987cf09b628b43e14059842e01643df81ed114a1bdc4d187c70d8617c40a883e70b4e0944148826d0ca2015c02a8265089e059c11287a2889f088c05487a70f5e0dec4e24225842e2b3411a87a6842f07b445286f700b205cc3e7844d042e172c2e4886d187d085e0f688a50e121bdc02c87bf02e61f3c3e589a30f8e173444287c283db01643df81730f9e08943e1899503da085c2e687c7091615cc378890512de1f2a10bc1730f9e28b458f869c83db05cc3e782250f8626543e5815103da095c29288830e161c3435985f1052209b4621844483db08943e181730f9e26543e58a2d0b9a1f1c22785730df617c4378890509ca139c0a880870e4e059c12b825f05220a5c2ff81ed0c8a085a4dcc2e90601265611287c3131b05cc4fe87ce913312fc34ec173140a1f3a112c0590f7e1a743e584db09121144156822502c2150404b80911132175c0b387a3131a1314184498d812a0244612489991321f1c34e8a290f95226602c87bf0d3a1f2c26d848908a208940b08af311321e8a34ec0590f7e12240b987cf07ce1a743e385c90b46136402c87bf15e6114c22887a302c22266566898d046a22624c6c095012213140d74899855a016404b809100ea01dc0ca81a9002a16141e182e906051a7634e80590f7e122444c8a6c92cb0a6c58782b68d3b1ebc02c87bf132a268a15ec387070a1a7202cc0590f8e0af43d189b90f4d0af60b987cf0a6201643e389f30f8626344b28167092e114c3618643182101660b987cf0a620af43d780a9019a11342b8805909521f0c4c9887080b3025c048805908fa252416d83d105960c2215ec37f02e61f3c298807500e601dc02c837b19460df41c0831b08721a7426b85c702ba0af414149f38b9a27ca4c6c1730f9e1364659898d0f9525960bb87a7057b05cc3e781f30f860af43e388710dde258c5308965016608c4564c2790f5529860b98c1b0f9d259616682e107661eca15ec1730f9e12b456441f38a5625920f8c51f0b6607c42384173857a1ecc1bd82bd0f6607cc0b9844d012e024402c8a610f7e144c3e183c3097e2fd418382a1059529860f982bd0f6605cc2888ba2857b0eac0f981730a221e9c53082bd095a11fc0c68bf694c329843cf8417139e1eba530c7a703e629843df8ac5846e1d9a530c1f3075605cc04b809100ee11ac28987c3079e12fc5fa8bef060d227649b8222857b1efc44e8a6083e70af43d984170f8e07cc3df848b0ae61be435981730a3a147c28987c30b5a144465386f7121e1bbc4b183a3183211142458763010e1c9c0a7814b0c1217f41d7846d09862b1260cc48b0ae61be4359844502a21e7c1e587af056a17ba15ec7c703e61efc24585730df21acc15e8c190f3d2db60e581d1052d21d6193844a857b05cc0f987bf0a261f1c3d380c1078a122c2b986f1126e24cc0498091010e1c9c07080e5014608cc1d687a302ce30845bf82230652095412b8b4483e71f1c0b985110f4e16b415e85730dee243c43a851b0f86329c25587a302ce07ca43ac8750f661f1c3d381730a220af42b986ef11be01d4039807716da16d42088c7c96db21d43d987c7194a09c43d381730a220af42b986f111ca1d8c043872716da1f0c28c8b6e90eb1f1c20b88750f86277420b87a702e6144415e85730df21acc37789630dee243c043872716ae27e41d782cd08fa121425881770f460854535819f13c317fc4d2c5f7007d21d60b985110b5a12a465342bd890e126464041738f4e0af424381730f8e126424584950f461efc3e1852312a505ce3d382bd10ea1ecc20b817313721e8c24b87c3134a1ebc1e485b118e61c4c3e58905196926963d382bd10ea1ecc0b989a5046e1e7c4ebc417139d269620b876b0f5e1d9c4f041738f4e0af4243844d00ae05ca43ac487089a015c43a87c713ae05ce3df848d0f4608d44d28cab02e5275e43a89ef0f8d21d6243849909161e8c43a87be857b0af43e385730dde237c4eb49f5816603041d2879e93af01d4039807713ea105c50b42bd857a1eac3d3826d13ae1ebc65e87150e3225ac3598cb7082e2dac059822b046e278265ec07500e601dc65dc9a713eb1ecc1c189f4997305d40af4cb78f66282c60cc151196d275e1bd89d693eb1edc4f1c4110b61275e3d389c580e60df41c0837f138a1a74127815d045208c411b80c8857b27d43df863f0f8e32e43d984170b6e1c54332868d12d61b2423782cd0f66025c04889e30f5e0f2415e8301098a0ab44eb87a293c7105c1c789e3183132e631f87c70756282c0a885b30e321acc65bc07500e601dc1c1893d0f6d27d63d389f50f4626e43e3863f8c7e16ca4fac5b30e2a1c4c494890517aa1f1c4fa87cb196b1644659c4db0f86129c53449f58b661c544948bd50f8e1c6c2f8871714ae0f9c659825113ea2cac3e14cb38b4e16a42e784d915361f0a658c4df0bf926f628987c30b9e26f2605c5a30b4e13641288c0a995f21f42bb4cad87160e2434e4cab812a02440da8159036532a60da81b302b205ca653c097012a15b42b484f10ba132961bd87ae994701dc02c837d0702)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2a15ec29f14e507561b28786820f12345c240e180662f6206fc29d12f103760ff8b688133056c0ea409786ba135a04ac055001a002c00786b4812718940434091813a1c82043c0550016003c006874a80eb1fe40c3885a80e701544a04059801a1dca02bc86b16d620fa02ac7a700ea1f3c02c87bb00e612e43e384b50f86128c3df84bd0f46085443786bd0df617c402a879f133e2b2412882570f961eac1ef85a880ab01643dd8073094612f435e805700aa1ebc16389b908ce00540b8405580b21eec03984b90f8e01543d980750f9e12d43e184a30f7e12f443786bd0dde258c02b808705ee119c0b881590f5609e406e8230810f01543d980590f7601cc25c87c7096a1f0c25187bf10de1bbc4b186f111ca024c0488087014603840598c150765021e02c87bb09721f1c25a87c309461efc4c9886e80ab01643dd807309721f1c25a87c309461efc25e886f0d7a1bc4049809100ae01541bd80c1078a1ebc07080a30162259c00882ad00ef05c4233407580b21eec03984b90f8e12d43e184a30f7e12f403b807510de1af437788df0b5a144c2ea853f0f560af43e585a30746166a039c7a701321f2c03b807500e601643dd80970122021c3e3869913221ebc3cf80a9012a1f3c06f87b3078627bc1c183090f7e1edc15689bd0822259c5944095810e1f1c04c87cb0b92025206fc0590f7602643e580870f8e1a643d787a713221e7c04a85c913ae1f3a04ac0590f7602643e580870f8e293c3e186990f5e1e9c4c8879f01520f9c3b785870b4e08d412887a30446085449b88e6810f282c3b787a7012602444fe85770f561bc437b86ef0df21bec49488e5126e243c46f8963125e17c404a87c3010e088c05180a90f3e041c3d9876301ba037c11987a3093608540d0819b052e0a3c01f8c79029617d41c886530e4e09ca06ec07500e601dc05980dd16d604dc3e787b713c205646564763812e024c04889d3060d041e049809113ea31b204ac0990f96025c04a807500e601dc3b1856f0ad2172c2888cbb0f9d021e4fe85710f4e01643dd805504a21eac0838087002205ac0ad8159019a270c11f838313cd021e043810781321f2c12880590f7632b40838b86810f15dc37b8a5701321f2c129825504a227f43b780590f7605ac3d1808709b22812473c65d133d1dbe02c89f30f7502663d3809909b21dbc3d780590f76118c0b088e70f3e264461487c691cf095c054822311ce23a2505c7af0d7a1dba4f9c16113e51dbe02c89430f750af604c89a709b21ecc26881c305790e8e02c87bb07460bdc35e876e937301643dd8097012201dc163837b079626e2451c8a3076528161f385a893fb01643dd89f388c61af602c86bd0f75278613c82288ec7016464746bd89b2026435e47278d5e01643b1872713f2105c4e0c931162126563a384d083db12d423040878dee243c37888e5010e1c9c24d82150de6068462089e081330264346820e8133083c3d58caf0f8e07b43d7896b132a23a41c983910f3e028c15689c10f66163c049809100ae0154656838b13e6026406f80b316d61f3c13c826b158e08a24f9c2370f4d27063d980590f76024c048807500e601dc3db81370166037c07082390b060e3459d499583da1ebc47483ab195e282c3e3409980aa02c4049809100e602624c8c0590f76032e11b875a8133026406580de83db01643dd8caf03d923f62f486969133106c4af46a7881a0f52322c3cd044b08e42c541ed8d321f1a0b9c17711f9039e51d86e880b305cc3e780e7044a19142e687c311321c1c35380e703da01643cf898d84722aa244cc0e702e61f3c32285c90f96089444146a781b61e8a322c0e71132039c02c879f0c8a2c743d346458c8a1f2c3e180e703da089402c879f013208e43d1888302ce125c5f087068c8b05cc3e789fd0f8605cc3e783e70b4e094411286450f46059c24b8be10cbe1b8c643464581ce01642c6879e844b0f9c26c8645044a308a322c0e702e61f3c2e485cd189a1f2a0f6c0590f3e0f3c07340cb878e032a073c07300ea01dc02c879f1322024c04889950f8e07b40b987cf01ce26342b986ef12c6037c05987a701821ecc09b87b70de223942e587c30ec6021c393837d0f5e2704055864509ba137c63a86008c8b1f1c0f685730de223944998763010e1c9c32286a708a5270602c879f0f4e024c4c88091132a037c06087b30f8e07b42b986ef12c602cc039807500ee04dc3db837d13261eba4cac7c700ee01d4039899103da15cc377896300b21e7c0498091138226541be837b01ca1edc3d989c5816604da4cac39d138126463d587c703da05cc3e780e7131a15cc37789630dee1b2c48785cb0f8601643cf8763010e1c9c3d3823304f21e8c0b38215033605dc11880b301821ecc1d883b3081610642e385310f7e016c5f8498d8f961f1c12b81ed1211262e0e184d083db1f1c0b987cf090e122c24a898b0f7e1f0c3e58a69195d039e3e380e7090e12540f640e78f8e039c3e582251435085e12b8be50e0e164a073c7c701ce1e8c4c687c307ce168c26c821681cf01643cf8a5d01cd1916472839081cf26343e180e70f4e264432286f110e126460b987cf07ce169c4c88bf70d3b05fc114464591ca028c1c987ae889f004405840e7931a1f0c02c879f0126024456580e701660f1443887b30dee) (ReplayFast.packedGroup 6 0x133a639c145027a0fc208bc28104fe0032072c31718e5001e00385728163038c0728117016131ce639808101060a1421782ed05ea14dc1b34c9390d217bc4194c8f8ae6216a145c85d10b60a2c41c4c8790d6105c41f4c81882e20da63ec417107131d64328417107531ce18b8bce98e3105c41e4c6d8baa168a626c6070be21b0a621c26300cd30fe0a0813b049d309624588cd08e12ece0068bb296bb0fd45ae456b8ad615940fb81d3096e08625c4c5311711195e1ea86330ddd09ce32b82728f5f1ebc14a4c23894a11fa5dac26906051b5e05d823e89db014c36b84ec87772ba40c7c4350866308c2de85b9010e063c1188bb507761e3a611cae9086610d429885c304fe021a574c38718462ba42e38bd915320e1401c823095d309fc14085bb15d2021c1c2807c9847252c2e28c1984f209fc60bc28112cd305612a829697f718ac07540258a5e00925f8c23317e12fde14080c3046128ee29d8a3a97e30a0405e822e97b3031c58f4bb592f608c40628b1f176a00da4bdc28112f50b9e1738a4f04ea09dc0434bbb8ca6120a5dac2e509092ece005800f0dd92e161b28145041200322b6c5350a6600120efc56d0aca077c10c4b7d86322642574c18d001a14ec5744b7b801e002c006871e96d3152c14b4b558c122d2e2fa80409683175c2e24b3d836606c40ed821a965314dc2e34b1f8a7614f40024b0f84f2171a4e3c9c70ae523ce54085c30a5a0012145c41711e616542bb86ef0df2237c359828b01d92c1e1c4838b0d692bfe11b823500892b6e1308ada959f13141e482350b15279e4f3817f00712a8e1e4892b897e22fa3cdc16b08c91d7e19684d48c0f08545da4505808a0c020dfc1bf001905361bd881512561bbc46f879b06f60e041bf871f029a2b3c55b414d84a20dec30388371546053449586f1120a0e041bf837d0a0a098c2ca883e8a0b1c7c2828afe829b0dec1c0837f0e3e0df403180650ebe05640ad880304f208c40a6824e95470dec49586f1120a2a8c4b7883e95ff070c2688bcf0a6e0c6a551c37b1076181c41b892b0df617c41c0837f0e3e0df45518aff02b205ac0b687ef0e86085427b85a904a2098c147899f04da1f64401824f046202f407f4aff89ee119c164839f15f316a4548c26304c2019a47fc5a70b46098c44646078c0e24ac37788df0f370dec420837d106a0e041bf871f15f623fc312c5b104da14443a9460786f6189441f86070e77172c548873b04c21d0a303c37b0c4a20fc551892b0dee1b2c1c0837f0e3e0df441d84950c0e13642688bcf0a2214e429b8aff1136003423885bb02ee093c09d82311005181e1bd883b092a2a8c312883f12561bdc52b892906fa1df43a08381159e091c127825104c6098407480670f3603fc3a185c7023e14442a6854f042608344aa82c3029e181c05180a507520f2c3ec4acf86f609e44014625954624ac378890506f60e041bf871f0c4a2b36442883a95970ab41d44625959614b42978625001a164c13e8ace95971344564c4d90b212a8e1bd838106fe070c38f4a918b961cda495c37b10060dec2ba892b1072121c1c0837f0e3e06344d7847f149e15d41bd838106fe1c7c4958839031a0df454c8a7902b6091c1278113029929e60e1815e9257121c1bd838106fe1c7c249848b0fde20dc0b5892a94e7074463841c9839a0722536c0ff00ce04f413081b7048d29a639785a894c329843f98493109d298624584990fe9297642a84990ff5015602a8b548e6f015439b488d80aa2232443c055110d1e5e02a87968f1701543c5477f80aa1dfa3afc0550ebd0b0602a82c08eaf01543ab475380aa1d4a006c0550019002e02a800a801f0154007495d80aa25723a1c0550e85141602a8504949f0154548473f80aa1cfa279c05509e51cee02a873a8c4f015431348b980aa22e2022c055008922d602a88b480cf0154033473380aa1cca397c0550e5d1cae02a872a94770b7c2404a2d80aa0164005800f001a00ec2404a0b89161142502c4f109a50fce02a83f707e6019a4fec233167127d602a800f16f527ce02a842f086229e24f7c5c30ca608c24f4c055095a0c0c17f83cf0089274e02a872f09a1090e02a826304c2090c033862706260fc24dec055001e2df234cc055045a120c34c847e93732a8c2a644f5828a13d24c9c5b713d211c24c8c4d5099e080c0e2497984262eca4b3c055001a002c00786a2928308040e242a786b60a9c18d491189622302062c0c50461239e0b587928193004c06448898a7a171a3e7c48b1572144c4444245848a13523e5c209040213423e3c49f08fd1f0e251847e8f7f084c147412d87b60f5409680ea8f7714b42e0410f882e1c5438987190d1a25ac48286b307220e4c1d785910b2a017c15a810f05a2139c5dd47b38dba11123d7c14b12a91eae0c7847e8f4f078412346db91be18cc2da85b107aa07d41a586da8f471034221479f9032059c3f54787903a136c40c400580aa002c002477391d21f7a3b7c35306560de20c1c18304511d8e11a824f02ba064a393c27f17f51c8621989108d7b0154006800f00161bfa34cc1411169194e103805980aa0162312c4db0a4a20ea202c055086a2be4006800b153e00e401b823081b7036c3fa44018802018c202405d803e01722cdc03317e10f9e0188b3c87bf1d345a043a3892e)) (q (ReplayFast.packedGroup 6 0x239420d84ea9913023c045844a98a3106c20e887f04be17fa623c1791877147c2384c0f8376019a5dcc90518a12dc6019803108e92dbe12e838319012d1e28f8ac984de16ca36ac31306791b4e2ff8371029e111a302c25f193913ae20e8b6e869b0ad4272845080b7053c225404f82ce15d4378893308aa0acc61083290dee1b2c487805b0df617c437788df069a147402782710c09013e30486d309d6013c011460594e613ac36986d50c1218140928c3a869b059c2ba86f11266115415985750dee1b2c23784710dde237c50b85b3069a04cc1f349eb8156095411145798a3a2d1a145c0b301ad097622d825d09ee119c14584f70af207843138c6c8cab189c2d445798baa1dfa145c25d08b614042338b710b461dfc0f0862684bb0974145882284bb0974145881e84bb0a2c25a8821090e12f440e845b1036144c50b85750dde237c2d98133103a206c2ba86ef11be1bc448287a90eea1ce41c188150caa2b24482825d08ce1d1c62384d109aa0c5c29f81e910fe2ee42ff445b88b60392145c4870af21364671888701ea0e0c25e828b13d60944644885b10c221a44338c0f0ff132262bd86f1120a32242cc886a99131bdc52b86f1120a164c42e87fb10c60854289854e851703d408d824904da0a2c2bd8c8f10c221a44338c890ff10a2e378890519ca1bbc46f86f1120a16441458863190e144c2db49eb99ce102c1c58389049a09240e1826d13d5339e1f884cd04993396441886a99c713bc2bc4ce184f209ec662c27d153d1eee21787ba97d707846638beb170d2dc625b855b13291bf666285a28d6b09dc13a800c8af312d437e86b50af20e241c586ec8dfb2f3c0e18ce106260c5c268816d00ce14fc07a87cb14691ad61c4838b0df915e62bc84b501ca1bbc46f846707120e2c66c831707de1ad40e18a3509a21f2c29f46b587120e2c66c831700f600dc35a80170a7e144c26885b30e8e09b462e8b7099c32f3c0e1815f062e1344103853e93eb002c4fa4cdf8a5230aa3d3c7a702e1337618b8527099d079e56381e7032532ee2ca8cba97d7332c1f48bea92d325a41c84a5994b21ac20f3c1ff03cd336e0a5887e997732ec4334cb5885e0bec00740e58712039236cc1670fd9079e0fc81e685f71734540423d81f2093a07ec36106ca1212072c0fd01ca0df41c5823d04d22f3c6268039006e01f403c8231153d08f625c837d047a09a41c580fd055a121c65a42f782ce1fea11ec2f706fa12f417d838b01ca0ab42438cdb0dfa1c4401c80370462001c05486d9047a02c266dc0fd01ca2f3c1f78a34996b2f3c65a4cd9979e01f42678c4d0a7d335e5b5883899ab0a2440c4cd38a2611da07ec37d01fa0ab42438cd3098a20643cf8a371025334e25c80fc99a3175c4e44ccf890e33362ba86f1120a2bae4b7882081fb2bac07e4cbb8bde20c2117c059000a08ba5a0c38b1681027604e8036995b050c6564c7198e221a2656c13b07e1321620b8814968308c402c8153007126462a981cb0a991d2e3eb8b370fd90b2e64287f483131a446524153831208c207ec0fd06fa054c1658a8b0b51116610a87f287e7021c3c7874a81fb0fcc07282ad06fa0e2c35d82cb04d2018c03284cf09aa31344c880fd0102116429f84311681116624384b108b103f607e81bf06ca0fc23afc8290ebe20c2626c4cf040613525d3c831133a1f92571c07f0a7d116665688210de21e1c40c879f1266116243cc8070512202a3afc82d051220aa36bc26503ae274a1f9c2ad090e12a426183f28d2306fc268445d837213521fbc23104521b5c01b43f3903e20643f5879f103615d44558b7e874f059c3f442f5859e0eba176c8df13e1054e1fa86ba81cb0e2465d80e508ba2e9a072c0e5067232ec25f875f055a121c17682cb07ee0e9c1fa83f305f60bd426284ad198e09b413d827d15c6054c43c800b000a1af44de80170d521a4426d8451189a28e2665c1bb09a9282642b8865141221aa65dc37d19752b8e217853715c5332629284d0998f1f2c0dd84d109aa0c5c29f4cc58c4e09843bf4cbb81ca1d7c156848707ca2f3c65d475f8ebe12e43af8aeb858e121c1568aea996f20cc651c9cf0fcd31ce10485c095d7207c2f788128ebf03941be875e90f306e4575800c8ebf0e2435d463f830e1212122cb8704c2098c120875f00cd039643c82450f961174072826d090e0e241c58cc100fa1bb45d384a3096a27d404a80170a2618fa43ccca304f203945b8424586fa328c072826d04d231cc1c5824510f2133c2df8365001e102c243807d13d612fc256853e90f3082443c807a848b09141f84ca3996e0b1c6514cb7994603941568487071212e465b4cc38af6249c5954cc1871601e2651c0e506fa328a0a0c85310d2219c0a0885a994709a46398ca3194e09a400782cb00ca26424f5c6fd13d61bb265fc81b0a26207265ec04d0e5932ee1c48cb7871632d638885ef0df932ce12b89088507020c1414ca787120e2c03e4ca587120e2c03d414185122182072c37d01ca0504652845d1926329c0e184d1094612d429f4ca7840a06f40af4c9384f609f4006414181ca0bb417b82ad090e329425184b9096a1f2c00681450f9600340a083bd194e09b46498cab0e2a24a4656c57b103d32ae2da85b318ea144c63e4ca7822e1ffa652c0e504d231cc0068ca38412) (ReplayFast.packedGroup 6 0x21ec0b58c5a940b121c0278a050a6e14e41be85730dee1b2c37888e50a22206c409896708e205dc47487ff17e21f52573c80111d21f4a502c04f199e0df424385c70ffe28142b986f1126609fc1408ae709b21cbc08288190eea1ea4448881295cf16a426889f3037e075c0e24a058c4e0f940ec49f38a6e2b9a282c3d10a0927be18b81d882df05bc5a8420b8b8a082410549db862e143a4dbc00b001a301c35448f380c60cec4db469191d220c2072c4b501c91426313850915b1039634880e5009e23cc4f98cdf0abe2a02479c04f177e0394027869104f609f44fa87bb009e0394348827b04fa27d42af8cdc87c3080450283e10c251a46072881e8b5709e447989ee8af7003400786a884170a0435e40e5809e03942af820b1502149427884d9090e15cc37889050b8210bc21888830d7913ae13d875300f5082e07284d90986276c40c40e5809e13ac0728627135103962438ccd09d60394027820b0b96327431385aa8417121c2bd86f1120a13ac027820b01ea013c5ac869104fa28d25acc04f0a4a2d64217843109a207044b786bc96b3013c5df8ca719c113ae02784eb0a4a2d64636c38918b70e2c35144eb809e1494275425d885a1702105c52500ce0c4c26741eb84fa324c007800b0e2106b63658a570a2e11c40f5854e828306ec62d88930dd9013e0d6804f028217541058ce51045082e2d18c51104506b60d6825d009e05042ea881919ca314463641ad835a013c105814099cb1cbc1fd8cbb8e56169a448c45300ba11420d6cce5009e05040d68cbb1122206a672c487028206b426c872f020a33944d185130de21bdc4998a570d96256c2298a0b17822eac5b8872302d2180414d85e099cb013c0a081ad19762074448c72b112132ee27f8626835b013c0a08c6d035a050402784870ae61bc41fa85d518a21f54345881298b706ec62d4c5187f22a442d248cd84de25520d6c141009e06b4105c20b0baa207c3958a9110fb0fe42d1420b809e05042ea820b0e5e0fec2d3420b8b4a05020d6c14118a232ec0d684d90e56206c12e804f098e121c43e89a30a26010c24386f714ae1b2c2a78951119a082a0d6c04f0baa06b42d18140997731440d68141009e17542d1872b103931460d68141009e22462ea85a690fb058446b41ad8282097402784c7090e189c43e889104c207740d688cd84661ffa0d6c043035a207440d8177119a2542448c04f028217541fd879690fb013c0a085d50c4e0fec0f087968c0b0e0c44841418c0a013c432825d10ae21ac26d885f028221f443749e784421152448c3890716279a302c04f04ba05042438a9504ba013c0a08891090e18142b986ef11be218c28986810b61224642c884f14522172302c2890f821d443c685730de21bbc62888df12be24cc4ad89050b6216d4289851f0f82218c448860496fb20b414488308a0f20ec144883e809f013c4118cbb16fa013c548850707120e2c1a686ec997732ec02788229977013c65d4b7d809e2df265dc38b07121bb40e18ab7049a04f407a84f30d212df64348487196621aa4dbc9b707e1227644e86f08b572a442d5489189ce235c0e68592824b0494222469199ba1a44006487b802a2df2348c5290d21013e261804e869b0c4c5e7404f809e13c41a646838d063392027c04f103e013c1a680e5193a2034621827504ee33744fa434d86fa097402787f910a6059c433885b090e095c60f882f10ce1f143c88755069a2afc3258ad704460acc448434d856a0d3443d8cba99cb21fc1b88c8f8296111a60fc10710f60b4a54ac5750de224144b78854809f0df402749db98421faa369c9dd0fc91a061c18c8689d706ec268404f84ba121c275804f0fea213c34084f101ca32742b986ef11be16d41368c4310351a063a687890f7a1504243885d0d020c742b986f10dde1be44948a95120a237c35985910b6216d45b086d28d031a0442e46d389ce07d460f468197aa1bc4377881b120a237c2da826d13b6323a027c4eb04ba121c36984f101ca327402785730dde237c2da826d18862062027c541090e013c3f685730de21bbc37c893311be1acc34049bd801626f2340c7a10eda16c44af851f0d01013e27880e5090e013a671c34308dd013e64e804f17aa1bbc40988df0b6a09b4621404f97aa1bc437b86f912661b2c359895b16e22c5c0274c9d89e20c4c1bb83f906791a062228443024a18243408371056a0c9c228404f8b1e15040274c43991e2b6c62146d389d609742a084870da61d243dc878510aa15cc37886ef0df224a454a890511be1acc2c885950b62257c22181d10a3e0c9c60f46d389d61b4c3fd84870f421db43988575142e1bc4377851d0a3e241446f82d30c0a16d25b7c68106e11b4e2758541090e2f5437886f70dde1be449989050d96237c359895b16e2311c58b8b6f10620b4c5dc895f0b6a09c443f86090d021b4a5b7cbd50a821bdc3658b710de224cc4ad8b6f020e013a647c249048e03d46074b6f8dee1b2c6238b710de224cc4ad86ef11be257c2da804f0c0b24145dc860489d72dbc275838318f913ae275841707061fba275c4870aea13ac20b8383104921d637c86b30de224cc0a8887508960c9450544eb8df21acc644848709d5314637886f70dde24145dc86cb11be16440f884e718a113ae37b86cb188e2dc4378893312b6))) (q (q (ReplayFast.packedGroup 6 0x1cde26d866515e61a3447487370fde1f644c6c3cf13191cde4b5868d0cca2e4c5de873692f320ec12b89790e0e166426c8763141228744db8c2b8a7230aa50ec0f9071628d41c48016941309ec13e89b692f31f043c687510cca1a3431e896b0d920e444748b0517260acc3f0880b046e0f3c13c822b0b1602cc26283b1010a1fdc20c8022845f20a4117882c912314e40e084eb0632135a117c571021e08bc4154763862e14dc34141eb84f607aa117c48909b6221438386c917ca1fb44008279046a27840bb84710a222c3c6348431045d1d7e24489fb05a21abc371871513f22efc093860912f217f222dc4890b621c54332868d16ba2c1444740db8ba6116c3af80db109e32045a88507943a25ba06dc50718fa21644e7896f09b61f7c383858d01b5141e686850688b7217c41987990f9a215c432825709b612242cc87070cca1a34504845b12391cde12b84db0912315c448870d0be233aa004c571021e0024284c5cf0a121cda341c8b7194d177e11587630461002600485df1062203c3418cce8bbf342c2ef896f0e0e1a3447487d90d06200a2efcd0b001232d42ef8c81139e25bc3ee87070e161a344b586b307220ebc22182ad097e0f3c67b45df8a8225bc38088df123603b413785de8c4b18942da4d0d882e25bc38387010e161a344b588df0d66240c5df844314da1112685c009196a15c40878825071217cc07689a704da14441c587530e2132d6419896f0e0e1a3447487e710221a0e11b8944801315c408782fb0b9a1eec4b88431196a002c00680088bbf105c4b787070e161a344b586b3160a0e444818bbd162e177c3414b7d8632070c03c49878a0e20da43cc879101d07e65be8832836b23944c34195836a06c40fc81949a0b12443fd422f97a608d42de8183045d251625f894498b709fc09c410f821e207a012c52f0b960092561c4c50b0921f627b8b6701321342087c10f103506be005800f1a0904e62e6852f0b85043e43e810f035e342c56187ff046e1d6c40e8819091204e462d4ac3904210bc21885c91586259a685c813081634264e787d495871c9c3ff4139879e010c2628af7087e050c09c8ac29a0f12e427b878a9a0b00343884bd3898a2f4a0d7c87d021e102c41085cf19fa06bc3ea4cfd939e204a0d7c4bf035d0f8627787ca835f2c240d7402587c2009267dc9cf0fb929fe2e784b314fe1612674c4bf079e22fa087c10f1026102c51f825719f620743d487750f0e20642ca84890e0e19944484337866e0de2087c58f0a8233a467e810e99d310bc21885cd12ce14bc2e1827f0ffd32ae5828b5d172617fa5aec4df02d2114a43ec87d103d15e62468578929716b4655424589ee0912080c01102010b065ae82c084bb14c412e89c91296170421a8073090a021c10084d70f960cc41534023891a008a56ec01d15b90066481801894db022c674495d879e25720b2c03502c90406536810096e70b445b9428389120a0a0d6c489035910162198404988f122c0f849b7801e26da5a0c48d188d2cc61c48b408ef70b0459844eb8a7213aa1dcc3b90ef5115e151845680ab079402a42f58bfa0abc2ec841905e92eae5d582b89a07110414a4d0186da110a675c08b011a0a5a674c14b088233a266ec4191861301e28b8c7908e1301628a887e977f09bc28f85b6940b13bc66e487d8706301443e8cf5177d21f6502887d009e33ac1128819103a206c2448c0699d72efc602ca0510452fe6156803d0acf0b345fc41af8b9e30142e7861309e2169431381dd0ace14a42b781e10b0e161411d82fd035e11740ca4a7f8b9e1dfc28085a30c4e07840ee8a7f05e615ba502cceb0b9228143ff47b3882e1eca678c0a90d1a192c4ce8b33044533ae6788820989b31346754cff939a1f5a67ec813102a208c20b8cfb939e1f5467ac0cb0ffd08961e7822499e3204c67887ff019633d24abc95712dd33e611c875a99ef0b341b482fe99e333c44104cf584ae1654383868d19e723a43ea4cf1903621f4409896f0e0e1a34332881d10322474110839290fb25c443e4b7d96fa20a2677c3c7044921f61c1887c821f204c39c87a9102a208c4108819082e043c4b785b101da1c1c28f827112d633a62cd83ae90fb204c43e8ce9009e33b664b87fe99d7026426a4ce990260f3c43ec81510fa208a673c96f19ab255c4744ccf990e32764e787e4977f2054409887d93ae1f52027c37d0ffe2efc43e804f0b9228125dfc04f0972013c2628bbf090e0e0c62dc8191036301e40988230e721ea440a87750f3e144c20b89fb059e105c2898a37147e0ad42d885e10e2a180426f8be0977f013c25f881c90fb013c25c887c940b17142e087270502281243ec04f10fa2efa5f8c00b0d512efe4108819098a121c40e84db042e1faa5acc8630a2621aa5a8c8510a26215a571c08115c5288e34887e482cb00ec03e8164937326e42c848939126208a2bdc00b0af5281629b89669127335440e487d897e013a43dc50b10f9117631383e509fe117222dc39307df02ac02e404f809e207a141c20d0a2e288a0b6c50d02da119a0b7c0810505039613f85c6809f333c072816f098e13dc027845b08ce1d1c26a831309a214e444989f30ede0df41c183ef07ca0ba45c385a30a0a07842dd817100ce003408c8147017a1ffa0b7cccf140a116c27b816f08ce) (ReplayFast.packedGroup 6 0x85438f88010196105c3d6873d0fae054409382530cb60954387465b86de29642224127852e196c46f8127173d1c7e4dd86df11be13dc2db846104da0b1462146bf801215c4087882b01de20cc4c686be8e1f1eb439e84ec8d7f105c3eb8151088a1aac46f8b54851720cc2a088310ba6095c4d3871b0be220040658bd30e9503be00c83d30d1620c40d7828b01de12443f68cf90fae054435f854b14191afe12b834d852e0446515865c81df106420a87790f5a1cf407787d719f21afa077c34d04ae0544387820d130221fc12f80a5123e1c3407781108e1f153c387829685171a2c0d7883104ae0a2c24887ed19f21f5c0a888830e161c3435985f116d21122302c2350c090a2e34581af10620a2c35fcc7b0fd90a2e345883104ae1afc145814f088a1ab448281eb910606be26c889113e607ac4bc81ae8d7f084c2718aa68d1717243bf887b15210a2e145854989c20d361b789b88517065c31187ad0e7a17fc2fb8041100209e406582350fae08ac0a8828a803320b400c851109de281466f84cf09a206bc06dc38b16f900664168019106629fc50e883080330bec2e687bb03d606bc21885c48013002434580db0b1e15c40878b3d0032215c42787490f7220dc6408b5110a215243f98491042a1b0437187150a9e16dc26c826d18860e241a686be8d8308542488a3f12d60ebc09387170e321c6c52b86b30be2154c2a789f909da29cc5b6826f14d9049e0938bbf0b351afe1c586a88a93131440382350b160f3c67d41318912105c4fd82cf0cca1a345ae83a31726223a02dc7150dc61abc48984488033002400c883b10721a2c420851309122cf406d8571021e016c32f86e30e2a04c43f7821517c6154c26c83890a9209b468185b68a93310c165c34d059504c6420805b0e2a1afc20d81970dc61abc32f883b1072144c3be87b10d82053c12a844b131a1f642a481308d83210420d841d107620e42448513169a1df43d887411302154c2a7844109be255413782948d7f20ec41c890d10810b2e1c5871e80b720ec41c84890efa1ec43a086650c962d7402d87ef02ce0e8c5bf8225856627ac447405b898a089462887d880332cf43458c1500b61afc3fa8497042a059c42f8417147e1ef43c4874d0032197c35789f916ca146c28c8bc908a61ae436086c312c623ac49786430ca20684165803f0152009c1d68b6285971ef43c4874d0bea17dc30485ff0296094c1654bc989be150c64783de96cb1c543718497042a105c09385b70aa626ec13784df12a9006624b821502ce1994346863d0c9625ac1d1801903420ebc054803f0bee177414d8454922716dc14685528d7f217c20b898d0283273c3ef405b982a122459e868b01b615c4087845b12261afc02d84170a2628fc0a0875f8d5e2c5c3af46bf92061afc4ad41418912199431e895b028226965b287a082831b244a8817712d62dac059814118a21fa43e882370459050610a89a480b7122422d875d0f9a1ff410a89a50cbe1abc3718bc9082a10640a0851710fe31dc26e84df0a86016c2ff4c77842a122457986f30d821104475829718af087c1c94141842a12245f1855309b2110414b829504a209b42d48ab70282189a5e4c215134a1abc0b3848908b628fc5e485170a2a315c57983a316ba150c2ff8cdb0891315e35c86c312c6190c1d7846d03352f2651f8215134a1b8c244845b17c62d344fd84df059e223a4d2c1670912116c332868d0c7a192c1d180191956068405489a492272cf460a848908b61a2c2b88c570cbe1abc371898d18ee105c2898a3f162e1d7c4898bc90e5931de0cb848908b61d743e687e70152054465b8415083231dc28b887f0c1217d402080d90c4224cc4728caa98ef10540a8848908b62d3409884df1922095463b4c9182a202a42ff85f70082316662c80d8826312242a7820d02612f261d28bc90761315e4b5898d18ae2dac28980b309121b242388177136631443e94c5798a21f9a60acb3d0d16036c0048571021e30543fb886510b2315c38a894b18fb09b4621838909fa0d341c5801698af12340b387c10f1a1d44332868d0c7a192c4b58455160a00645b582b3015202cc2ee87e1101617dc11b803f045a05dc5e14c1580122cf460a86af00121a2c63a898d139a1f8260acc51098a08943f04b3d80121a2c2b8810f104a20ac39e8779105220cc4168489082e144c59e87ed0db208545f184df12ca197c37187150aa6049c5df8955029e30524b2c51317c6137424486650d9211544b2872297c72f8c5794b3d905a144c20b84c516aa1c5431186c912a205dc40082350b1608a411683cf04ea02cc3eb8b3d02a200f406b4b558b6e20041368235071208ac34e838b006d1a2e06d8571021e1724117cce5045d04c60a880a90d16111431083a501b204c45aa4c518d1a23a25f8c26d192127de106854e88b700cc017803113ed08be62885a281b7002411780db107e217441887590f2a1f245ac885510c621ac6438489147e27ec167845a943b25bc39bc977134d08be2b8810f045e1d8c44886bd04fa25e2117c571021e08bc3b1873712f215ec448c89101f631924bcc0f9146a282239bc27b192609f40078bf0845f00241178571021e1cdc42c825709b61664383868d0ee60f3c40482370b16121c2628be50fe91cde4bc84db0e6e083a504c3891981)) (q (ReplayFast.packedGroup 6 0x203c1f484171005090e01c823d0012129c6538242807300e400482930c0b0c5c29988b686b70d7c1ad89b0836f06dc1264293994e00e600484ad047a181401c82928c372cac3fe42938d6a174c2c283cf10020a4c40746058c0a12b40044605847a090e0048a0900e7152403988b508fd00e611e80090072090c22e81c30b52093407a872e80730e2c3028389194a00dc01c8079045e0a1c2bf822c8c0b0e241f9c0390076120a11ec23d00120e2c29983890ea601f211ec38b001225e41c484ad047a00ec3a98535001908f65dd83f2831711fc0c5815d047a28b22fdc4ff0b51159611a8a9c8a9720dc42b8c81075d1526241865308f9147e2998092867b060c002833c830708d40c14503892226ea24ec49118f5106642e885510c62f8c3fd43e98b6a25dc2c943e58376221c26a433d846a26cc039822a8667261c41c41e388ca078c23042fb84722bba004c38300110b2e3a487850f7222520fec56f0aca07f410c40c7818e0012149cce70fa5092e343837081b302a406c420b860e0c14199837883f308d455441e7846a2ab20c1c275030507962d4833d152107860f081748223079413540e78182233a06dc3c31585021601b80390459010611c83c71551009e0fc882a8033140c55040098ae2043c00c80091122009c13e876316f5009e4488c6912f22dea004c0190012009c41f882512de1c1c34688e90fb2032c4014027803200242b8810f14fe13dc01386fd0b3e189c0dd8ccb198e0fa4125402789ee2e1c1c482cb152100660048571021e006401380411122021413e80950a6e0c5c45b8b06810b22446348979012901062b8810f10be0214020885d12de1c0446f891b01da07d40f340418a2213dc26784d1062606ec020408590be021450e885c810b29fc27b8389071633641f2831315f1009e2b8810f0012009c04285110032036c08880e7041610bc21888910517016400289bf153d082e4598b0f1015039e55f868d120623a410580e70f39082e55f896b177a145428b820b07620ecc20c859a8417095c538814b19ba04bc35686b7120a17c4149888282231444407827907160e243a986fe81b700642b8810f0012009c042811101b6082c43280ef0e0e1a34145420b8a3a147c0f3c41712de273c383870b12d61acc5de8b6b19ba2c5c53840db8ae2043c0048027010a14445ac84ef140a337c26784d101b61af2088c51302221a3447481af8c361f9a088c70701dd021653f84f70d1612e45b38461058a2fac020ca910ca9009e2b8810f001201043458027010a1c1c371865f022225bc682820a822315c4087896f0d161fec4078111097209e43f281af10c617343dd85c5086216aa0d7c2151376267c26c8251172a2f72020c08500821c5438389a701df25bc435404d84ae2cda020c027010a1c5400c80090ae2043c026804080b716a41288544809b1abc32f804d09221ff439b87310eda1f4420b854a809b1c54371865f009a016c20b87fd10221f9c30389bb042a267c13684d904a2092412385a901221d1c31381e70461016e4e787150dc61f443f389bb0b6e016c26c826d06d22b6c6218627058a1b52026c9a70c35010653f886518ea31f42db40278032021438380090ae2043c0138cf901dd009e02680850d5e197c00c8009131a15240a880a9032e11342b888e90d121a4c4b18629177a2a341d2802701b202cc04480410bea17ec30486d1093a083414a826d04de2454408404d8012006467c81970a9202a40a886050d121a4c45e89630c521c3c5de804d01b201042ec85f481df1a2c30286930c5225bc35f4085835e0214248801905f61a34004844d0e3e1cdc47480ee8c37032c4084085803206bc17d80090e3e1134628808501dd058e2fa85fd007e058c0d040e781961e92042c6c90e6e08544b58bbd0d1a240c31e844d07221c3c3bf80e70bb2178c025814b0bea186c01f80b7033e02141f340ef8d1a03bc48187e70f3a1f4420b86c08e3f00644c6868d0c0b23a42a4c6050fa5039e2ec866916222eac1b780e685f715c408780090d16152408882fa8d7f1f941d2880f016609e448a4549835e002400c868d11d2152424886bf0e6e1f422a4c68d12d62ef41c88903089a152438f477f889a2c4239bc0cb0fd11c7e3648b110e1f0b3c23746bf99f21a343028ae685f71a34511420b890e218c17d85cd0f76161c35e8ce9086208ec10588b285170a2c1c841af80321afc004870f0e3e06bc088471f8d1a095c1c882ad03d6219439b85948e1f006434686bf001203bc3878a7f11d21f82387c68d10c60a2c5d346bf80121afc67481268d7f002400c868d11d20e443f0828b855a07ae2598b98835f29fc093c0cb10150446065880e81df23a450e87e6803300242b8810f10560064077865f0dc61c1c38a81270a260442093c019024e1fb424886bf0fda08542a9836f137611343a5825304aa095c387412785160446419868b03d620c2077c571021e002400c80ef0ae2043c415851310661a2c0d78831024e044435fc0cb1001044612b81110e95049e67c8605100103be2b8810f001220ac00c80ef024e20ac41984910fda0a2c38d85f10e321acc20b87790e7a152c4c687d68a970544224854b052e0a5412982550cb709c4466428b882e2d52093c0090ae2043c415801901de20cc145858f0972105c22686bf0fda) (ReplayFast.packedGroup 6 0x1a8c3548b4d16ba26cc11685d9137a08dc2fe81670ec6029451c46a3810a0034007800b007600d425c80cb041628e41e488e90e210a2e1e1800d001e002c4f7828b0d4527be006800b001e00ec00283bd070610f2042c085153d27ae4bf80088bd712cc2f5408593d60dec21c8971010a28e40a889eb06f62dec00280591766105c118826d147a03b24f5c0851472003c006800b0e2227ac2e78ce70d7927ae4f5892d16f527ae006800f00161c440878bb3010a275c51c4085846e003c006800b010926a628089a893c701840dd89d293b732545bd4923924616224e3c5d316bd248e491858a91cf10444e742e595fa19c2063cadd0b61031643982e5030e129454b8431018a0fcc54c88e7018d26fe11a8aee8f6b1ed401287cc930f241410f859492f3105c2068811004a20124bbc14f02160a5a4b6c8091022144c4f1496790d610444254915882e25b40764913849a091c09e8c66922327343ec48f790d62d642d848f388222012475c16b16cd22462d285a709fe1d0a444c4dd196121f60c389108f5f1404528455d86120dec1c0855d150e277a3c7c167092e136c5f047778d1a23a44194763926e088c2ec82550bf91bce25785868a7b12bc29e46ed828610e234aca71076110fe033888d15410b5e41f898310950aee15d800f05ae1a5221cc439004a10fa201c33b08051b062b988668d2b0dcc181468b8e0e1a341c84567881a159a199c3331081159e37886ef0df223944b186b3072200a422182ad0acd1a0e1bf83810dd914ae11a8810837b06f441142f584ae0854635828e822f009440b40e586d21bca043c2790b8900961be802501ca045c004853105ea2c9434180870a551a0e1be82df001114ae08b842f86fa142217ac37d022e062c072802500120bd4295842f0a13062c3ff442f9582021c140831715ca23cc34542f586fa045c00480250d29045e1c1811684d320c44168a291051045e284881f022e14240eccc291041054e0ae8190822f045c0a984f713e5054e0128509022e23dc1be815310da204c40a8025067e23dc2b986f111ca240c37789630dee1b2c499842f0f52206c40e8819160a2d745c985fd05ea176428b870e82a7045c29b80250a120c5c2e3816f13de135c4a082df1361045e01288f70a1203943418087009e045c27b8b670716118415f881b02a6123c249801702d61fda0a9c37d010e013c40984f714be118208bc5090d06039460b802511ee0394341808710da15cc37b86cb0a12045c027815307120ba40ec851111ee0df4238817717ee08c403c80bd07a21b043b7826905fd1b0622e8cac83b303940028b3082a7009407280871035045e01280e5010e013c47b837d0b8e0e2408b828105d2076443e86c102a5076626b81d91281021e56085310502021a341c7ff0a130394284827918d225e414545098ec6142413e80e5153d1426284802507c7171c1f185c48a130394012850904f231a456d8c430516189c18980f907e11426284853701ca33140728979153d1426012850901ca2a7c18b8682821b04343d7441585a210522a4cbc11206153c2a68c411301142613e85c68863061c61143b3806600bc1d9877c882b10541d7442f806600bc4e3877c885b092c430888910a1092e3bb8bcd0ff1039644880250a7203943ff41538ede2ed209cc53901c90096218842f004a043e1458966804b2454012837d0012043c4e485c9027222440f48431085e10b42058152831300bc53841538eea1ea440e881503120b341d7869712d6239448286af1a02054a0c4c4ad0a91043e1be8009086210bc284402586fa102c21688910f1e043c0128189102620542a081e90eea1ea440d85770de21be447588e50d660b441c88cdd0886179c3dd824a831307a440d88130312123c40e41898ae61bc437c88eb11ca24143598033102a0b4458b8153920620744108b570722337422187bb12aa244c5db4025804a1e3c29c8431085e054c43684f70311054e1be842d0f1e25dc2058891021e15cc3778963102a0ec4059815318d925de44887fe8f1f1e3c448881e8f1f15dc2168891102a1bbc4b1853908160ebc166878f194924561be88911025244e5ab8cdd14b523ae3778963075e2052467c81f113e2052466c231101122d653085749157061c51d415384fe054a444c4990fed116622c885090f7267c3ea47bd944e11d23cdc4bd0f35078e25181e28f770c94221477f934622ac505474f90aa30843fd473790c6125442a471f90c626ec3fd46fd8bae170a295c52b11651b565f7820a88b311644cf87dc8da3199448e46c18016003c01a46bf879a304a35bc3c9158514d625c88c4830b14d40c2468b8a66276a29ec187046a0a4e34c8a9c831700240de818b086209f4560418b801212b40de8293085e00240c5868b1122002a0c5c00d192614f40c5468b837a0a4c21780091122003c1f94293837a00243438293001206f43438ca70a62021a343c27b111119563a5882c8c0b0cd41bc43ed944216c2149c605001908f61b0836508f906f601c8009047a0a4c1f681bc85270e2c01c838907061d3a0dec293001a06f41278509895a01ca149c1451469090e0ff820308fd08f601c800901fa020c0408ca707da0634645406380c62bb201cc24300721424004823d04da148c0e187570c0a134407a86b509b2093412883831022))))) (q (q (q (ReplayFast.packedGroup 6 0x300411140418082163c0658851046e20743fb8a9f10b202ec423802514fa002205dc16704ae12343e0878d0ea225bc38387010cca192c5f28ad70c66041c11184e501621044206886514fe20ea058c3d907aa042414e888e8083218c35c85c910ca049c41d80410fee0f3c54f8a53108e104440580c1046e032c05d837b045608b4058897510a209b40bb803d090e059c45885b494a70df4004412790c6049c35ccb151015049e54f81270012211c1d5882d10b217244328c7516e6202c1e78a9f10b21f043c68751046e07e4065858b0fee21442438167146e0ad41598a5306e21e8c35686ab0ec6237c063412787560f3c54f812710a2202c11b8b1d03f2162c2e487f718ea059c40e80bb0b922194243837f00f22ab40e184d90b3a114c12386b904da237c2da40bb802202ec21d4aad80f2070c4fa84d10a7e1ad45c54aa19122098439587430b452a7e3b3823710152a362e48584817f12b45af89490b9202fa4c2c237018226144f74073828a01ca543c4ad15030b844d789ee94ff09e459c4a7d879228524bcc979100529ee11a8c608a1b23fc3a1850d15b129c6442878f0e0d29b63f38cd501dd297e5f6824e93e725bc383868d15cd06fe4f781bf13e527ae4bd88eb8a6e14e400245cf870a173a459c0db0b9206f22e7c4bb070e23ac03c418185c206044f7456f99e6204a081c9c90a62290c0a28439020607541b089b081af188c06b452f8b4a2a2c51c42ef89e213420fec411104d077625f84f103b9030e00284390a5e22ca01bc0c3006d07762e785a30b4a046c2c281fd00ce07742b783c905de27ac51c41fd8b9e046c03283fd066a07f401d8264817f0f0c5af84ad05c2174c2dc858b077a2f6458f80bf0475006625a80188807169c20185a494b71c843938a7b000913f627e8d0694b32ddc1ec4a3b828a10e251cc5a3165e1692516cbfd0461289e1b284388cc71f5c0a886550ba6198c01286b31306209a27ec4fd0b4622bc19c800a94430d840a180048527061c2558292943b11842318c4d0e8e1a0e22b835f09a1186e1be86830c3628360e1846113ea115c5e7461b84ae1364277888710ca220c38685f10c3609b4504cab7022628d2294c5270a5200121d6c3ad044609545ff476382ce1234499893715e611541d6832905661d8a502c4890a2a338c2a642b18bba0ac42ff49f589a20d7c26a49f3870a0e0c198c4d109ae0cc418d49ef870e0e1403c48f78b82170c5408145000914ae13a8c5e837b06f44198acf102106f6295838f037a2aac57d898d194523b615982b500421b24289872316e216c4389863507aa0d24581428789122d72104c26d0ac900ee0c58401041200ec14388ed0b9227bc47b83c303f226da4f7c81113b708d455548f7878607e447948ed808200ea143c03b078607e4400403b83161004104859f0b92173c57d898d196e0a1c41387d702a200ea143cafb136623b414387150d1a23a447b87e0850f1a8464d826d139e26dc3f08235153a144c3ef403b8076111209ec24d048e04f414349bd8a261a824dcc32f054d23de51f87150e261c64346896b0c6a1acc1c8893107b20f544fc867999ba110c07583410cf123b64e787d8873302a40a888ed0731082647b82090b1a2f4c4dbc9cf0fa526ce4e787da928310d400248f797a62002104c40b11ee17042e2820904fa14dc00248f78316036c57d48ab91ee21723dbc1c304991e6e5e3859089930e041bf8079058e1e6a07ec005032203f21c5c7e70fb600ac3ec438986620a9c264407d90ae1044421407b87160e2403cc07900fa01ec00244c9899211f23c5c811030e30b2388c42110951c1616f87828dff219c1f688688d7b20fc3ec87ef12de315402646a99086125c3f846a390aa125c3fd4685908e20ec3f08863081a284a32cc58b15fe2bda2bdc829092a20b2140cc9b1186307213fc27f050222ac00243f3804a0fcc26884cf1282019415343f3804a13e427d82a71282135a1f3c5b103ea16d21cfc4bd12850a2e40886a11005059627b85a308c20ce43c5410f9016201c2448808820705bc2e183650b89039608181550239029618d84d2812b085424b819a810b2bdc105405991be18cc625403b8d5a1aac31a88df1895003e3dd8390801b17841f38c3b0c19002e27b8b96800b00140878bb2800b005c4fa85770dde237c01d800f001a002c00280590b6a09b411887048077003c006800b082e10444ed40358c1e1be44d1402b983a10845964017810a0034007800b007600d400b80950415005e04a800f001a002c25c86a9098a26f424380a500560a2c21c808501ca1bfc2e485c504da059400b839f0d75005e006800b001e0214605801682cb00ec01a8165060213f453e40e5801e003400586a9002e00ec01a89b713722ac45ed40a580560a2c21c800d0016003c0428017007600d428888cb0d7a025410584870972131435489b7137a16445ed8709055a295c0728300812b00ac012800f001a002c1458b7b0f6e10341e783c91472273c388402b801a002c0078085002e2ecc05280950a260a2c5d9800b001a003c04280a5012a2dec20b8017005616c424487150af61a343518a9e814b12b41f9402b85162dec5d984170b621c54364828b16f61c3c20b800d0016003c04280170d0a1964015800500b216c438a87130e2e19943468a570e0a) (q (ReplayFast.packedGroup 6 0x122422687390f521dd4332864b050e26343cf845517fe02ac1d6467d903a20844428a710e0e1fac346898d0ade180e56787fe822f106c20781171045145628a881d042a065c40c848908d61e7c5f187871042172440f84c717aa1bc437b893314ae243c36584550aa606845fc846e8a2b009440b85ad103a206439c87a90eea145428b867d103e2f5437c86fb0d6617c43018255184222242a186090826323a301c2151656180c14b467d903217241b8ca7110410d0640985410e0e1c04385868d0c661acc1c98391056a1a141ec83d5021230c422180eb06820dc433e86308d0b1044206882315062052331cbb9188e225232cc4df02d2222a30dc2711525185628d8ac8824b1074092445191ca261c1c942b1856211422ccc807092a202a27dc5c90b8513e65b8888e81630074058445d8a62024a1c0c531099d03fe22e807a81e70dfc07f407981e601e207bc0f700f103ee07d807881ff0e0403c409f813e01e2009c01301fd004600880fe89d716543f2449d85ba0f141de443583b227d2192c81b0fd62074595892710dd06fe1de8435086606fa0ecc4f70252219c42e849d106213bc431848f09b215cc37b86f914ae1acc0ec83250bde15342888b5914ea102c3dd41d989ee13bc431812910ce217424785730dde237c37b8a570072221c08284d903b213dc09483f1101e13bc27b85d714b50bce2098c3083b3218c247884b0f921e543ac886b16b207645e882f30a9d12761bd83f0864b0c942f743f189ee04a443383f10fca00e4277886310ba123c1f9893e87e313dc094886700720fcc27780cd109620fc431885d091e113440783f1106215cc37786f90bde258c35987bb12620ae409b8cdd0c2a19a21f8c12909de13dc2eb84d900720fcc1f8849d0a22170c266c27910411276431886710ba123c24e85730dde2fa45cf8369059a0f2c16384bd05fd127646a871e87e3218c43383f110b904e6041807f087204e2094c4d909de13dc01c809b06ae0d9c0948831104e20942c8840d0e161acc67c8cfe825304a41f985910e0e1a3467c88e90fb223a420687da87e7212c206883e825304a42c88cf9193904a6383868d025233e4511412988020fcc38586b308860db406587070d1a0e4438586b30f761114380863312d626cc488879b07b204dc49886dd061a04a405b845f8c3a19fa200c0410d090fce67c89f286cf026c27b83e906ce0f0c4df43e9878607e4407438792ce22aa1b3c357013612ec67789f286af132404d42d7997e16c204dc4ef09ee026c05080af82de13dc01c809b110e13bc26c80af10c6217442587fb16b22084248871f0dbe237c35085b3107e09b450489ee815f05bc05784ef09b2032c16b836706ae1ae43f043678d721f7a1abc4b9019600e4443810509ee13641ab8491155a1f4438380a904ae1a34325822316660e5a1abc5130196164412b8c7b0e0e1c045538aa50f421cc43b687f10fa21a3446f80a9072e2f442d9832505e709c44c042d782de13bc26c882d10561fb4289849c84cf01043f0416f815e026c27b886b09b212e40b7861b104505be06587e710d616443bb870681cb1dcc41540af89de026c27b84d91016203c40888090a2612743f440a18ba614d204dc09b0ffe12e4050809b02de13dc26c80e508ca0ab405741d587222092057c0af1001071641c84910fdd02be057880e81cb00e427d888709de117c0b8838d01ca14dc16e88b70ede0bfa072c011002a13ac00b8c930d7902be3458882814305bc1e183cf0972026c27b8039110e13bc26c823b06ae161c3ff838d16760ab417982eb057e01e407980a104920944331839111ca1a3435687070b22195416b40a189b216ec2de8ce106ce133412682510cc60e4434687070b32203a04dc4f7007205bc2008887015e032c25c83c3071a2cec15f80790136028404f843b0b021c9c0c9823117ee09e40aa83e8815f032c022803902de02bc1c680e5097213ec2778b3b0daa020c29b81d5038a171c26b83f30ede0c1a072c4b9015e05bc01c84ef04f20e3459d86d50cb22ca2057c16f0072221c27b84ef13de032c25c80af04f22822057c387015e011420084d904ce0394040833706120ab427c465582a21f9227cc82104ae1644383870d0d1a17c41c8865482df0dec27c816e95871c1c31e89d48d7b03c451a44f9819612e41e48363858e01144ef416f8072221c27c84ef09721d941e482c704762cec232837b06fe02b40ad83a900aa04543db816f05fe0a9c174836309ad0d5e35e883a82df0de41ab816f16512ac62108802955b16443fd4a9f88222112470ca1910b90766435886316b2238201cc37d09ee00e441084d90072076440987d50d7333542c841d983b21ae427b84ef0072009440f8a7f8ba62d6a0c2c185024d076627b803903b1241e299820a8d7313dc01c84d911621ae2470c8e10b6522c665788208d730df401c8009103d0fc650c886a87d3099c08e403980720c5e1be818a8073009401c84d9062e0fa443485910e02237c205862500f50fa618b84d9195d0c5e27b8039110e03d403d8a3503862e1426b835d0d6a203a01cc88701ea009427b84d906fa00e403d8a350f6e09b4128811b07e20e0c18b86b5101e0fa4483886887d30fa44838c708a3f15dc40641278a3e0012083c3ab081a31d4012884680832634020880a8177) (ReplayFast.packedGroup 6 0x1f343ae8799126624dc5bf83a3050e0892368c83310be12343e6875d0f3202ea33ec6d1110902ee0b3825712de085c38384e70c9602ec56b415f8eba11ac0af81dd10d619f4419896f104620443838701031629b44b58633109a26144208afb120d19f60af84ad11a203cc0c6881082bf19f43b984ad01e6057c0c68a97015e070c1ad872b1231057e33e80f30ee6249c25680af038604f42ce8a9103c22f3c26882c302be1dbc23d89e88cfb248c33e88109247248c5628810924f2d7c58c8b5b12471ecc57d8cb68da31b44383491389a213541af831a8f270dfc0798bcf038627d418d8063123108163c9853e827b091c489813d040a11fa48cc24704ee09d40024907875e0af41ea48fd808a0c1205ac0b5110109fe13f8564912b22543e14687810601fc21c868691cf2b143f288d587e6230e4e788309157232c03984fa912b0b1c079815908c91af611b86bc91270d8446548918c36230c5ba449d96b2217204bc0c1167210ec0e186b5093a2e1404b488f89421182445c52309a10d561598454866f12c44c44305858e12e41e48309060a0d5419b487b8962254a43bc519084a285a285c40d164204da1b5c40f06d6110a03bc0650a1601da3eac5c10b8609ec34547b3831602ba3c3c8e904cd1dce435885710ca29c43fe476b8a2e301238fc7db0152209a375c4af12a50d6e0a480f3179e070c1ad86b5000a30fc54c46df9376289435046d584e22b5234ccc030b29182e20686f10dde1be448289630d6616540e8860a8d1710cc4a0460b8c6a0ec4305844519120f640918bfb0bf912062558187090115be47e83ae894f02a462c442b90ee27ba04ec42b1941004e009813b0021004e04e813b002510a64af851d18dd109e34c822886af109c13885b4868324cc48282d7923a08742c940ff859a00a2057c0af095a129c07f82d710421e1c2c8870b0d660d5c40b84290682162a1abc02510460d5c16b882101fe129c3c385910e161acc38380af0ffe2b143ea88130d0a0f0c3d9881485af02bc3ff8ac50faa0d5c40982d7102e0094411838313ae205216bc2d708530d5c40980af0ffe2b143ea80ff1032129c40e87390f521dd411a879f0ade1fac0548693092e19441d68a3685af0f4c05787ff158a1f54256858b0b0e0f0c2e48afb06ae33f207fc7ff06ae204c06587d508521a2c2e4882301fe239c40b40ff88520d5c40980ff05ad1a2e21480af095a0592214c7ff1042032c21487d48d0b174c537410384ba040a33ec4ad130a0f0c1708ba3008a241a301c35d1475129e30187d50cfa02bc2538cec8cfb0f3c3ea860383ba2084214c35719ce204a1abc3c90c0610a4057867d008a0d5c49d82c7175e15845fa467d8852180c02280af0cfa0d5e3018429015e0d5c1b8c23b0ed50d5e34587eb10320d5c057818d01e50d5e1ab870d0e362bac05784ad16320dec23f85c9102a1444350882286af02bc1ab8371103a129c46843578be210a405781dd103a085458c85c910f6208c12a83568cfb12841e482c7060a0c2416f83368cb705dc4684429815e1ffc11b876a86af1f540a880af095a1ce43ba8197042a01141bd8815082e1ffc214865b06d211241ab86af0a2225ac4f2465b815e0dec40a8417079212b418382cd01e60ebc0c6896b08fe1c544f84429842a054437486eb0d6617c4224899f0c0e094c32d43578aa6154424b84d9175e20620b8c15902e10b5e05781dd103a2e1c12882d70a7a1ffa16bc0af095a1fac10a87ff01961f5443d8cf10cbd03462148918815f0d5c05780d10d5e1a342b740d186ae002440b867d0a8202bc3ea815105ae208c06884b9068216142e4882112ae0d5c057856e85af104451e82d6815f263406884b906ae00240578a1c8cfb034440e8cf506ae002440b88130d0a3422297c1610bd50d5e3ff835701a2032c1e482c709720114184830506aa07ac19bc3371285145616381ea86af1ffc06884bb137e03441ab839b08c1045e2e68bd681a314bc08b8aa30a5e206406885c90cf9034608b86b70a5e0344551811681a3045c06887d50a2a2c743ff451590361fac28a852e81a3206c3f5852f0a2a1fac0668117103a085440d8819091a14bc01288170daa296c3cf88150cfa1034448825110f6197c31e864b12d6068411180d107611b561e48589019a08ea297c7ff022e0f2429781dd0e3e1b5440a88230a5e206c20b81dd104220642468c1f0ee61b7c40b477386fa045a38fc7eb046a248a36fc197104220643d487750f3e095c4b782170e0e1c04272864b15ae18cc05882228dab0dec08b452f822e14bc345c37d102d14be40c881d1036208c20885130b621c54364871714ae1c64359881b1046144c2448b4d0e721ea43ba8445088605440a7814b06da1f544c0898d0a9e1fac26f8b4112a9045e4098009102e045c411852f11ce1f522edc411091226f438a868d11da0e42297c11710361ffc11b852f10422514449452f83ba1a2a1a0c3cf07861f545228814822f045c40c88210012205c4b783410cf9045e40c88130012205c40d81dd103a12242e487390f521dd4297868b09b21cbc3ea856f020a02a40a889cf0d1a176c20981170daa0ad44c046d58cbe1abc14a8bf108891af61e6858a8d17002440b86bd10460b5c38a868b19ea206235ec5c9162a1ffa16bc41105ad1a2e409881b103a))) (q (q (ReplayFast.packedGroup 6 0x1d0c19a8339011a27bc15485730de21bbc37c863512c61acc0cf8859108a20e4361840d00520b5417283d6833f023455b89ef049203a42b986f10dde258c31a819f019a02244028803082a103409b83d7016e117c186419f8ae61bc447283d10a0a0bfc62e8ae6833303c4534408f84fa09241238ab701ee03c439784f50b4a17240dd813b158216a439780670e860cd419c89ef05522034044823104560f4428281a905fd0236243846110d9022e0e181bb01ee03c41888066811308c4115823317f901b642381dd109101ae153850e80d31c4441f4047808e08e43b34047895e14c402486eb101e14c43758025100a01a429886eb008e25e40a884450d5a241431a83d50616164426c838080d312bc298847d059a011c02480250fb21f6c3f2840d0add012623e88931155011e2988ba2807301ac03487b100921f1401c87a10116023c02384470f4a1abc3468acf11d21eb2035c79d00921f1401c898d0f4101a602487c500721e8403482390f3a0dec044406980721e840248aab0f89012e03c8066809306642bb4047881a105c3da4039811a1f14034806b009201b4023804b00720f7c24985750333067c37c40898112022c25387ac811b06643e482250f9a1724012806900d601240368047009600e41ef81dd0f821244046808b011e090c28888cb08160b8c37284d916690b8e0cc87c9044a1f342e48aa10f51090e0cc87c900d201ac024806d008e012c01c83df03ba1f042488bc1033e1ba2112c1990f9207740cb85ad04861ee41128118848701a4035804900da011c025803907be06643e481dd0f82144c2488bc10dc618f40cb844d1349067e3598c888333095c6358cea8323128c58c88950aae2eba0b9c8950a62089201cc19f0f920234036806b00d2012c023808f009206643e080390596136c24b8555033e1f240cc87c10092012c034806b00da011c01c82cb092e136c45040399116067c3e48881011a022c01c825108c613641a6403982e606643e0888b033e1f24440808d011e00e4231851109b22f7c2a840399116220423180390712135a0b9c1990f82222c0cf87c91102065c046808b048611a423f815d0322095c14b817309361ea43e282e3112a1c9408c44699116220437a42e388fa11a4443807901e20b8c002446988d2133c150832d01f60a9a0ccc88b03322d4c3dc4199833e1f2444088d102ee066412b890f0cc233aa0ccc167011a02240cc48a197ca1b8a445c1970e8e05840cf87c911020234044808b04ae0a5c32f863d03321ea40bb87a508fe2a5c2418919149e297a32dc4ef1115067e0cb8881033e1ee4313816509ee2d9c3278747004a134429185d48c4f05940ee85c90c9e0df408c417391020234044865f0cc218f452b8172833f220432d87c1092e11340cb808d011e2694487863d0cc21b8c675855517821ea412884d90a22278c2d4847d099e189c4dc4173978205cc0cf465b83ba1f1424c8881011a02242ba86f7121e196c0cf4881910212b43e248818946121c0cb88810dee243c4d248818092012c034806b00da011c2518bd5059506f64258ad3107d057e0de815e847b1e443aa888080e708f4039466f857219bc16a47778ae61bc447285ef17262ffa107c4db041d1dce2e98b188d870db42078442845f08bc4348c2910d508be11788228d7312f40b2422f8baa2a8441988690d72219442b84950ae61bc44728393045e2a840558832845f08bc5508857092a20cc2f7884d0f9a1d743cc85750de224cc4728635160a19642f246b98baa23fc4638165152222bc19c84bd00151a1665d85a28bcb179430086310bc20a74096455d802a244a275c7730b6101f603e82eb0822259c144884485d71044423411989721b0c08c8af104762a0435c42bf8972026c2ae41198eee1a0c25c8119001200e452a807b135e0bac3424119815e1a0c3bb86c30972057c1c6855d167613640948887055a0afc03c809f0a56049c08f8277049e0924265825102322c940a382cd0816241c27585b107ce2282483c831104a298c2c948a19142164c383896b120e1e743ec87e1076e14640c449078d1a2672450c83f0fca22844ce44eb8e2a1c4c482859309d633c441847778d861a0c25c823b015e062c2ae81290ba632323b9cab110091b4604c808308ad1b0e3418a7f0d7312e404d80090abb1574231468389721ecc327cb6709ee15763a384610d0613520d7c391055a110c67b83ae82df1c64359871512d61a341c8890313f227020afc15f097206bc0b7851588c6118415f82c5044a1d1c057818b122505be0af81af044a20cc26c816f09ee29fc43586b90fcd089625c8b27014106be0ee886b02be14544b787070eee06ba0afc7fd10ae057c42f82250c9e12fc40886bd008a12fc0ee886b0792161424681670aba0ab456b8abe8c9f089442b815f10be1ff43b9837d0c9e1b0c57984d9015e2044102c6d10b52078413180f303861ccc4fa82048da30ffc3a182610da1193e3fe8857044a1dcc432837d02ce190c328809502ee02bc4088aa10c9e0ffc3a1859f0da306ec4e1464f8792193c1288a9104460b0c05183a88c9f16a427f817514f203ca112c7fd10ae057c368886b03ba2194419885f044a18ec419848d02ce1f343ae8799042a068451b82b50566241c2ec864f18a6263a483c2b3075a1764629422582ce) (ReplayFast.packedGroup 6 0x10e42e781dd06f6046221cc5ad03ba10e44028119019623f221cc5710b5a2bec40289bf08721f6c53b89cf104d10e60658804850b10e440281e70b56212c0ee82848b5720140f38439050a12cc58487db096610e4673882716862bec509453582a2283a0a1c2790b860d9462d85ab028604fc2ef44398a6a04a440281e714b61c9c0418439144e16fc0a1813f0bbe12e450e4083810e25c40414535894201ce0398a428873170c30184ce80e701cc4e442858a6a0462041c7270b820a142e2407f810601fc21c45e5844a18dc0bd45e38c6a1a5a2f0c67304490a1614285371831177616389de821b29cc086428595c60a12083c107107504f60e1813c8bb31c5431245d18872001463985c482db0ea43a1816d01e5166e0a583de8af315c43f9824b1985155e4348857184a217a293c22d045605dc29345178a2e27da2aac83d18e210340128848835f1acc0d7455187be30e2197c32f0c6115263bd84bb09f9149e13689928a1f0b8c0ad423d833e056a01cc039047913a601c84e88003000401c87768a0b000401c85e482df00040b740b5800200e405a40bb8072000405d44f9800200e43b542b18072000415844ed8072000433140b1800200e405844e780722222253c00100721d8a1d6c03900020eb2063c0010072031a006c03900020032249c00100721a5223cc00100722ffa086c001021911de0008548831300e40c44469807213e222fc0011621116e01c8b44888f00e4276442b80021d7a0b1c03902c50fbe00089648263000401c813087bf000401c898087a300e400083ee876f000401c86da876b00e400087ce80bb000401c805c804700e4000802281c300e407043b38072166a1c4c0390d890d9e01c80010af10abe0008039055d0d36000895480070004001432f8002178a17fc0010bb90b9600085e085c700042ec4243800200e443f4225800200e4306419f80720004304419d800200e42f34071800200e403840538072014a0ccc0390c01061601c85fe82b700e42fe410b979e0cbc2ae40db8b86093c09f8a2681ab135c1ae833080df12c40c240318936124c42c402f8cea0b52016c8fb00510006017802d0eda00043c486ef12c600cc1d9402f805e2de2016c02f0f2223e40178791005a126c3c680010f12258c61383b2805b00bc3c8857500021e24018802d0de21bdc482890f033a05845e289d50f1a2e3c4b78794806712c4019402f805e258c03783b2805f1dc406a87790c3e00043c4802f074a2b143b440d58c3e00043c484ad005a00bc35e822480df00043c484ad15021dc2019c2e108550006019806f00021df406a810b0f0a123406d876c821700043be803300de2402073c5c30b821f2c34540d5806200b45b886cf0c8603543c28199006601bc000877d02162aea06ac6cf0d9a24bc06a87790ee200cc03780010efa00b40178b1b17961da206ac643006601bc000877d006200b45a184b309761e344ea876c80671e44000877d00661e640378a5b0ee100ce3b880010efa03544f780330466039a019c76d092600c401988da81ab1da4018802d005e00cc54485770f0a1bdc37c86cb125e0b8c06a878d015213bc528877880df01bc3c8819f0f32056c247878d0b961e544b787071252090a0adc19f0f3200043be806f0f2200c40168033151215d43c286f10dee241448786cb08ee14444f7896f0f2a172c4b0878d02b627545b384bd0ed90b8e0188033091e334a121c06f16f1067e3b8806f0f2200040cf814d0ef1067e2d6806f006600c43c88a890f0a1744000877d005e15dc37b86f90d9624bc1d2876901ae1db4249877508ee14444f781c312c1035e11980e713dd01be000877d006200b4037878501ae1e640cf878d09122544367864317861db44ed8770833f01bc3c281dd0f2a00c4019819f08ea17a4363419f80021df4243848d0eda27b4085c2350ee1035e0378785006200cc2e485cd0f2a1e3424487bd110901be018802d00de1db406b87990b9217343ca878d09222b0c4b740d780de1db4000877d08d6035c3c684b306ce2e642f5874709a21354293838308ad035e018802d0066144c24884770d9e190c4ea406f80021df425d8cef0ed2173c3ca802d005e05444b780d70e0d00060178033033e1e0422d80010f3201bc20683b712d61abc08585cd0f1a122424887850eda33e4172410b833e1e04017803300de10341db869711ca00043cc845b02161e14244848d0f1a1db4551858d0ef223a43b4410b833e1e04017803300de10341db869f0c5200043cc845b005a042c3b684910f1a33a4112cb3f0ed1042e0f3877080df1e440178033189d00060cf8781005e00cc21083b70c1e1be45bc8033033e1e040178421076e1a6c36586970c6a241403780010e3a090c3c681dd0f2a0f541ec82250b22165427384e502161d82112c19f0f0200bc0198421076e1a6c36582430f1a07743ca86970c6a241438e80390b2216541ea83d903a20c8c08584e8833f067c3c880250f3200cc017841711f60ed20cfc46b001200943cc819f082e08944b586af05c60b964e6876885c71af43b84243806200cc2898478844b00943cc8417005e00cc1da419f890e116a0cccbc30ed903c64d98826811f09f412381bb049203c4033831d156e03dc14c808b027603a427a8ac1004a047c39784cf0b4a14942e4808f0332)) (q (ReplayFast.packedGroup 6 0x203c06587e500f2321c05283c91185029603c8c87101e032c3f284b9142a2bfc2ee88c280f301e44074085847627b203cc07901b6032c3f28655010a218c05289ed046a2bfc3fd8305106223a4054869313de18a42f880d30c0e2cdc059826d04a208c45638820814b01e406580bf01b602941e48acf06c5029603c80cb03a9021603c80cb0fca00942e68aa3125a235203cc0db00f2173449689710a4a170c03f81450186203c1ba811703bd01e606d8025014e144440782df13da0f0c57f882104f20a8c587840515ee02140e08c6505b22f7403c80630222029216fc0db017e203c17580a70a220b7c1e48acf008a2084587837f15ee0ba404242df81b6203c17581d58fca009446a40a7901e215405f885d10c6122406d802503aa137c26e82df07e620fc17587e5014e0f2456789fb008a0b341058085099a2ca2053c83f07e61d6441889fb059e2734357868d0d920e4c053846885d70f3c64b42df81b602fc42a885d10c612243ac89ed046e08d43f282f706f620c451181ff815228dc34986510759075605f885510ba218c24481ff078607520ffc0bf03f210620eac0bf10ba20fc01283f3009a0f241e789fb10621f9416889cd0d5e1ac4346896b14ae0e4c21180a708ed02fe05f80db158a26340e2c0250a6211fc23e82df05b60cc40a9c1ff02a502fe0ea87e50b9a0bac1bd81c5017d0bae01283f303aa19542e6886301b6111440786af04fe239c31e87fb008a0c1442a86a305ee14c44be8c1083ab009458c8b5f10620fcc5ad8c9c81b7203c25681d501b615fc26280af0272009413c89e103260e345638a350f26044c088415982b2064a151c2790ea507560ea8511104209e4144c75313dd075626287fb0972215417b80db0afe15f425f8863095a217424380af042a025c4f0804502ee025431d86390c7a24cc45e86e308aa11cc559855281b7296c25684c5104209e404385c301b60d9426581c30dda28b20e2c0251062273c1f483f281070a8c230404f85d6013420681d50106013c1758afb0b9a041c10a82890a2214c40e2825712de1c243868a570be2154c17ac441052d0a261758afb009e173408381d50106102c2e3826d05e90756175804d081a0752141c1130025075618b82eb05062c4c25d812908c20ab44b787070d1a25e44df839b03a90a0e18b8289032e0bac026804f15f617342c7840109b6122444282570e0e1c2414186650d92295c2d0895b068a104c12183330512179423a433385360bfa18bc2eb008e2bea055c0ab0a1d0bae18b80ae85130a2441c408385121fba027c0af009e020c462818a8107102c0414289882e10340af80250099020e1448afa809f020c25f8afb08160bac256804e85d7057c20b8afb0b1e062c25683330b1e0282041c025009a103420584ad0106200a144c5c50b8209f429b85d0841f268c37c86b30efe1eec15b82e30cd1076e1758513153d06e60b680a30742119c2d4816104a222742ba41b781462b2a080c3fd0e860fd45488101036d06ce1fe874307ea06e42ae41b189860ddc1844119907e2b3441b40f186ea0c1a036c1b103b606ca026c1b5041e212c2e4804d154202ba026c20f109606d42e4804d0b4e100c08a80af0e4a2012026c289108e04643f88215036a083c42585c900da0134421825101e213640b38be10cbe1b8c4ff40f1836a083c42585c914722a2c4028087162a102c078420f86b60a24423804d041e210a1adc289108e013442184db00da04645f287f0851306d42e685250b8602bc104c279100901b602681190d52211c0da8ce90fb62a8c2b8806d0b7d0816089852a836b20142b8820500da212c12b81b5104e29f411b87db02a20dec57d8a0e840b06d4413815f009a210c2a0820510960a243b98844840b013408c81b5104e2014057820506b603cc27f818d038632e2102c1190fe20134421854102be21142898be309b208120dac805036a082442583c119ce1f6a1e0c15f009a210c4c2823712ea211414484bf108d08260af857100da013408c86a9036a210c1c787f10e8a08243ed871f07822a1c42243c1842a144c2538be30c42197436386e109be0e9459b86071682154c097828584aa0d32104c119130a08dc04b8816835f1a344b581ae836b2bec41a815f02321fc402688430e8a06d4422848d041202ec4254209908a15c403681190fe2013442187450263144c51f8131085506d656281b4823304644138acf1009046608c898d0fb50466673884b019a04644028bd30b9206d657d89b282332aac11a880481372214423404d900a026c0af82850b92212c026883501961f6c21c809b02be032c14285cd078226fc47e404d8232209c1638119104e0a1404d815f0b9a211c2e4884b036a128444786bd09b21f6c44181510e1a17c4026892104121fc20dac119104e0eac2b88a7709721d9457f85dc82330a1404d815f0b92212c4b787070d1a23a406587da813716ac42384b3013604644ba82371009046608c884b013616ac42384b3036a20d42f980ec836b09b440282370d7a25d4413822b106a02cc5b581b50d2d16ae08c85ad050a15042e9409b8b5604642d682850ba6026c2778b4f0e8e196a04dc5cf023216ac057809b1009177e3a387a68137026c3c945cf82321f6c2dfc439109516ae402898d0fb604644258acf0873339c41341198b5a) (ReplayFast.packedGroup 6 0x18942568c0d00d60b8440140b1892e059c38a87130cca2b5c5f086350746137c058413d9002011c28488f304721fa4407864711be06ba098c37d04721fa4098880f032a202c5388807042a095c2ca87070c7a0c1401e8bad02e605844048491034104c61be81b504720f342c281dd151a204440588f3026204f42888513101211fc0a984d0827b0f342c281dd04721fa45468811100e23cc09888051016125c0b3813d04a2167c1bd828b0e2a192c56b81b7044504f62d481b301e504c62ce83cd151a0dec0798131027a1ffa0dac2390c9d04c60ee858b151a08e40988a53009904c6401880910161fa424888110a261cd44b686df0e2a136428a880702ce04c41f741af900a16b40ee880b12da193448784ad032e03340d788010d060f3c403809500d605dc4608802835f065c0d78627100d06be0ee880b100a16b44b6809502ee0dec23f851109d506b64b78959035906560ee880f008e20040ca87e9079a201445f881111e625bc38387010c96237c31981ad0a5e059c40341ad84ae088c1ec83d507da04241a58122832b13043224143808e20045518a71101504d63a181d707fe14944e9412d84fa09ec002852d09e222b41ae84d30482169200fc5910b2a097c0e8832909d1006e00d801f034104ae29c868a815b02b444341258df21acc37788df024904a62458a730392235a091c96f0e0218cc2da8271022e029e48f80eb07b1025e0e18ab700c6157203cc30d025901a6221891106d226d41d74047808e01a409180a702520f1c17d807880d3025c0238809012e011c091812b100e0e3c0a184c50786043c405867d00d22f6c0b08ae700ba08e40218105032a113c09a4143812e202c1d3867c8257029c09185cd004a01344b8852508161a2c07385c30402095c26c84d70b2e0c2c5e34123812e029c012804d009e200c4b787070e021c2c346896b0c661acc4818393072204dc1ec84451262048c19780a08253339c04b87d2808f029c2568097008d04861908678819f09e42de8102812f025c5628097014e033c0c780a7012e2ba406740e3953227ba067c96f0e161acc027891108860da40538707012e1a341c882ad12d60ebc16684ad04fe27a204bc0a7004a013404b804f0286038c2e680cf12de1c1c38487010e1625ac31986b307b21114488812b0d86048436e83b103121f7c3ee84db0359033e06780e30afa25bc094870681c7029c0d7823500f208d4053814301c602ec05741af82862f4c2c384b9097e038a0a1c3cf019f095c04b85950e0e1c2c346896b0d66033c226804f11d2050c481839112621eec22f414381961f62095c9cd04cd033e0538025009a025c02780cf0b1e10040578279025608ac05985950e0e1c0438586650d1a25ac36486330d66240c1c88b93026e0f543dd829d107220dc324828708d104ae11b823501c5033e49580a6812f029c1e1892b0786025c06781f901c725bc383870d0d1a17c43c3825711d211643c787d0812f029c58d823712ea0f1c060898d012e257407182f1037e16e41de41298d1a0e4409489d8819f276c03c80a6817717340a18086814f057c05d80a7009902ee1c787b2814f10444b782570e0e1c041f6868d11be18cc1f3835707aa0f641a58243123e199c0508397053a2922050c10901d501f624680ba80f3009415f406989b61a3c34688a50e0e0b5a023c0470389003600680790d02259a006c07d0fca0f3c03c886b00d2029c25f883101422154006883f1042062c03581b4801b01a4613800c80d7031c03586a107ce02741a8849280fb01e405388310f66259c4e7400d814e002403c8967106200344e7898d0fc900363fd80a110aa059c42e848d014e002403c8967106206d4435875900fa1a2434788df117a18cc45288990b6a0f645bf812b0566003203ec069097e029c51182eb101d01a605388310142215403c886b10c601a44e3885d00120e1c03e80cf091206d438a87fb05ee19944768b7e819f203c4ed8069814e01a40c58820818f1a5c4b588e50e2a0e441c982b3018d01ae38a81af0e3101a603c886b00d220fc0678079036a21ac05086a10b6a203c4108511093a09b431284ad157a1eac16d806b0126064603180f70491033e41f886300f2028443587150e2e25ac52b81bd019e1464168834310ba06443fd86a30811064629e880e819f028442a80a7106201e40da87150d1a2c144358069032225ac0de82cd0e321acc38b8a570cca218c3ac80cf030a137c0ea885d095a2af454d87fb088a174c2c68654819f028442a80a7106201e40da87150d1a2c144358069032225ac0de86650ce2033c0ea8c2f05a90756143886283231c4c31a87150d1a0e4c08483d8819f19c441f8079036a21ac38a896b183a02cc0de871b0be201a405388631062028442a8759019e1f940c8880e819f1a3444883df048609bc23c8395019e0a520c8c66500f2029c43188310142215411b83cf0322217416a8a7b05660bdc35184548323218c4358b590912149a08bc35707ce090a053c37b014e01e44358655190e274446f80db9042034e31280f281870d1c0cf8b6e817f0f2455440a780f2203c11b8a7c814b148c3e340a180f2028448085d300f2028440780cb0fca029441881eb055a0e0c4b38398814b0dec050c80f014a01e405381910141029e03c80cb0fca20c464389ce814b)))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c205816d021e1a2a0b6c745106a0ebc2a2814b0765050e0a1881682d71364425881704a204fc0a1c08f11d504fe128804d1092205c2d4886f0de2239426881bb0e86315c4134131908e04b629285cb025a170a067c04d019d022e04580f2820327bc0e189f4817f2f7458781c10d15026e1ff81008117026c0458209102d026e045826d0262211402688490e8a213440b81c30136212c471884701561bc437b86ef120a1b2c46f85b30c4a2494288841d0eae134408284d909de164c421848b09da073446b409b902e070c045804d1542201413b85d50a520bba045c04d1092022c4218131108a122c05f884b0aea1bc4482813f0286171c292809a8287022c4218131108a02fc425884d009a212424585750dde237c44c86f70d961bc4482874505a6097c40b84ed083a189205fc143174a02fc02688490262211404589a3108502fe0b58143009a212409888450116210c24586f70dde1b2c46f816d108e13c42688511102e11c400980be82db2134486884482d7070c40b4143826221140a185cb108e022c421804d1092122c3a2886f102e1bdc37d8753156e1b2c2f8837b0a2223ac128846f106a047c60383b282872a8440b408b902e050c09880150ea6070c55b8a350a7223ac0898c3f110e022c164846702d605641188804828704c400a88170ea62adc51a81130022221c0458ae300ca0b245cc855b0a1a09aa09fc817156e28d409f8113002104f61b28ae3087904c6098807f80fe2012098c13104da0134424884d0aee1bbc46f8963100a05345d283af0b6e0b3428889b08263201454c88170ea6070c09e407f809a01fc42580cf9852212203fc131031e01fc06781430462288460d4143830e1fc40c68177019e013442485770de21bdc40b88e5121e177c07988270286211c24d82150336059c42184f7149a119a0a1c5cb1215033e06781318262205a09ecc3f0ad9001e4f38006826314c45874115833a1482087c1c10e7d02fe3738804816b059c04a408b981e244a025c1c10376022c002830f062a012a009c247049e098c00940b18406081c2958247050608c2056c20d00d502ae0268b0a814b0e544134085906230a44174055858e078c2518465128613241be81710e8e1f0c28880ab010a05b41d4833b080e14c402a4085814a021426482c703c6128c23281710f86120c1e48511059a07141bd8ba5045e16c438a896b12520ebc58640a589920b1c0f184a308ca05c4052405589b2015408a8ba5049a208c50f8820810b132416381e3094611940b887c30a46021426480ad008a02c41e4823e81630b1c2518ba0815b02ac26482c703c6128c23281710f86144457a874712861af41e5816d07520154298891910422e94283822e81570e7426482c703c6128c23281710f862bd44a180ab061202b402240ab919215641bc40858946109c16381e3094611940c3817080e313542688ae306be194a035c07104e500f61e583bf004a200c3e98805148e147c004c06b102200f440780ab00121fa40a18806807b01ac40885c9010a0f242c48009007a08ea035c06b101200243f480ab100e02c440781dd101616b4217880512da1c543648b410e3617c438c86b311e6021401e87d30e6a02d43a181c70c0e2cdc4cd8271050902d603580b1101e077440585ad085e20144b6871b0be21c5c52b88090a2600243f480ab100e123401e87d31376268459b40b18156021403588090b1e21e4004803d079212fc31640ab807a0024042823b0ec902160428801008e203c0048682810b201c004803d00d620243f48801008e203c0ee880b09221f4c39a8ae702ce07fa035c06b001200f4256808480d701ac4bc80b1100101ae004803d06e1002601e87d300d625e4004880b03ba284c407400980d6200c4bc8009095e1504055880f016a02fc35b83c90b9220443ff837d100a01bc040810f059a2b4c4b585d901e5043e10581a7090502d6400806b12f202c601e89b6815700f4035897914261f4a035c181001301ac1bd800880d700f43e9815100d6203c4bc8a1080d700f43e9800906f6200c4bc88090e6a054422286af0d5625ac46f83b1075e1adc16882cf0b9220445df80b4801300f43e988010012011c402880f139e10444598978807b02ac058857f00d602fc05580b10afe01ac3b287e90162201c01e880f14e212fc40540b180d60f34098858a807b02ac2bf87e9100e059c0ee880b042a1724408806b079a1d9c404803d12da0df4026403d8a26125c38a87170cca18f43648a5708aa06843918553055a00f455740ab80d60f3435f85850fd212fc518880b100e29c44078aa10ffd01ae035894d0156201c4008047101e077440587350b92204405888090012043c289880511e625b44c687150e261c5c38d87e90cca1b24476863514ae17c410a85a10e460f641ea8b4d0aa6137c1a1829f12ee1d82058c06b0ecd02ae3ad806b9002011c407823900d6172405584fd100d02ae4008047101e077440582390fd2125c0b3806b0b92033439a8b5b101228dc24b8167042a0acc055863b034200fc17185f481570ad41598933094e0a1c055406b902208e43f48801008e203c0ee850911e61a0c4038167027a1cd4402880b092e03341e787ff00d6094c12a821f08f2281c1cb406b8fd22004023880f03ba1a0c40381671022202c11180b112da) (ReplayFast.packedGroup 6 0xec1758045002609dc527800506b20c1c18182a5013e1aec21d85810d09010613a80b0802708c40c580b1002e000c17580450056009c0ee8091146a09240098a91013e0ee415282bb13be2b8c2c080868057000c0c58027009a0e34040804902be2bec21b8ac50126144402080b300560e2c4e788248083000c0c58027071a02040248437158a024c2998017008a0774115823108f6082c2c0868500822a4419a833913d1024e3d5847d01260b6c07b809f0492051c1318156809314c40244081800609dc13a8126800712b4001404195be100a001c1dd0076005c243818b004e01341c68041087608dc2c1857f0d0a253c040826d04ee09d413c800502be2bec4a587150e261c5c38c868d12d618d452b86b301ca244456982cf000603263c3882c810308c45fe81930e5e070439440418316009c1c681dd013e0aa41528041002608dc2c18aff0afe0324180868501021812020c18b004e0e3404f827700822c540644013802e062c00982290382064a020c18b009a17240af802715f60e3404f82990166077401d8017090e09b413b82751296032400287150e261c5c020866512d618d452b897319ae000e289833f00060f5205dc9f50e560932001c0a300061fcc2ed87ee800726ec191830d000619fa051c7ed1052059c1f7403b804e005c0c5838d0a92193c27b857f09422ff4116809f05560a940054027802e062c01384b90c9d009e1e18a8703ba005c0c5802703ba04044f781c313161ad408580b1015614fa013c4ff0e5605d44f78385038629e455b86b517ba089c16e83bd027a035200bc2351556009c2c7803b0a7a062c34281f90afa028c00b838d07e22ad404f4017804e26340518091016600ec29e818b01561a140fc857d017607740c18235009a0474136869d15b6092410d8ca915221cac17c82fd0262079400b8311006d04760af894b05021c5438c883b10721acc09440a3804e263401d853d0156062c57d868503f215f402680bb02be07740c18235045609b413b894b067a055438a87130d1a18d409181310e5e1cac1c983d9014603a408e41318b52098454883eb19520dcc18782f903c9048e2c783f1048a118205dc53d004e062c0af81fd03ba20b441585130b621c64359898d19fd009e11a80270526003402380270316013405d882b02be07f4091412f97a2045a091c25712de0fb450787010a3a053c46f8122804f0034023812f105220b426d82350b221c1c4b586c90262174c379802682630034023812f105209e42b2882b091208d413c822b0166159441589e102ee060c0c5804d08e21444587868b026e2092097c00d008e062c02682350ae2095c2ca870712d604bc052827913b608ac4e28824825f0034023818b03fa16b40f3800d008e095c11a85d3141e05444a287d68253057c2088235131a13144f6844512221b742ed87dc80d31a8438a87190d1a25ac3598391055a01a2076c14b04e20a42055c5c90d0902a6057881e814b057c434408b84a22a4414b831d029e056a03fc185186d0136026884900fe30a4425407f80fe013442480ab0dde03b43a286f111be1b540458845168e02a454483b3106a122c44c824311ca24cc17f829b08aa0dec11080a481db022c422807f01561bbc46f8963025216d42d8846d01da0ebc41a412980fe16b457d804d1092022c42280a901561bbc46f86d5168e2264112863704861bec2f886f70d961bc4499874501c603b461e85b306ce05ea076c17701561bbc46f804d00fe022c4228b4711321b5413688050bca08c4114819718fd038e245812902d216bc46c82ff053611ba054c07f01561bbc46f808b102e16b442180a915f6038c2d9826d100a13dc1c289ef02021d4c5068bcf113602c42ad853e81c701fc42180a90b5a2bec04588170a22076c28080b989a2070c4f740a98116211405586ef11be205c026884900fe16d42d88a1904da1444423862509e21344604804b04922a441968ae1096e01da045c07f0b5a02e457d883501da09bc026884901561bbc46f86d50de2239404589cb123608941c98619015202da05cc0ed100a09b405c87db0182038a05cc3ab00fe03b413780ab0dde237c36a86f90d6624bc0a88939044a186404580b90749022e045882681db01fc05586ef11be1b5437d85f1102e03b42d98925106a144440281310fb60dec02688490e8a04bc4134131818227bc54c82e7136104be61e815113560a5412981ef055d043e25a8568819f1eec15b407f909a033c03f8844819f205c4268209109a01344248817019e212c0968847091e043c43786f1126604c40a1812f027e13dc421821d08a504be0a1804d1092205c0968847091e21bc37b8a570a2e1bec2f886ef12c61d144028b0f017e102c41a83af07620ecc0a5812f052104c6426804d1092205c067884b025a211c247810f10de1bdc52b85170df617c43a28a91063a04c428888eb0a9a153c08f836d07be01ac61e4131902e098c548872b109a04b40268849102e211c247886f0dee295c28b86ef12c61d1439984cf03820c3c002811f115220d42e3840b07660eba087c0cf1096205c4268131102e08240b5804d109221bc37d85f10dee1b2c2478745021e1444475811f180e11c4237880502ee0ecc4bd8834821f05ac0268849102e21bc37d85f10df21acc37789630dee1b2c2478c07100a)) (q (ReplayFast.packedGroup 6 0x110a022c70316c1009600188670012029441e855504ae004a00fc6d507ce067a009c595141e1c1c3808151029625ac46f891b07620f9c0c4400980061504012804d003e020c03280450012004c023875510ce214c42d883d0aaa20bc03f80cb01920ab403e8390808f009402680af0132215441f885d1062011c4d184c30086159a057c0210e921d3439e848b0bdd026604c882b16022094069882881331144478407f8006009402685410eaa219c429885b107a155441780c90196130c03e8391056601fc35786ad12d6241431a841f05a61d84051407f8006110c4e683690fc61144021869701fe0c0a03ec68911ca1a344b186ad0e0e107c22182d300fd004e00180130eaa219c429885b105e01f43fc4013804a013453085730de21bdc37786f91266239448786cb12c61acc469801310aa20fc1f9885d10621fec1798029083e2c145ab82cf0045004e5308cb28013019402280130106007c2928009099e0c2c04c8025009a02bc42a83f310ba195c4d140af804a013405880ab1072103405740b1804a013458980af81620f52055ca671345026600184cf062a0c2c00a8867014602a4308807119c21c2c62440098006011403280130106007c2928099001202bc406898b027209e40c983f6801300940268a610aee1bc437c89330c6a1acc5338855107e0fcc17b844507aa0f6422a814f00110266012804d003e020c03280450176150405580990006219c2aa82570a6a1f8a055c0250026149402183cb099e130c055832d036102ae18d82a701e1026604c80d50e8220dc3ec848b134605444ee89090df221d4207825b04b21acc05540d5881a277439687dd01a7268c06486f10c1628aa065c25b029e283a064c4e514561e6c3568b808177000c42d8c2910b902c653286a4815f000c410896f0e0e24a445a881e815701fc22540458a4a004c04189ef13160112032c01300ca0524292898b0702020c012870509521e0c22e82db19c20644153406580260e0429284d1010600940f980dd00ca0a9c4bf8487199a02a204cc3f30da5004e04184d9002622c4054401389b2004c65780ab0a4a13cc04c8083101d02ae00984d9010602ac657880e815702ac00984d9195e020c26c80130a4a2c3c1518139015e28bc2b0855f003e215442e877f055a01241818043008d02be13c8a2106c208c41158005032608cc27a8c45008d02ae00984d90106149434380ab08fa0b340578ce10b8e102c47d83af195e20fa057c5250e0902ae29284ab0abe28bc2e088f70b8605141ae88b701f9004e00184f30a4a004c4068099961e02fc102868a8027000c041886709b2009402685910e161acc38086330e0e25ac27981050a4a20f42aa80a307b2025c517855f0026216c22183af063e0b3c33c40138006155441e8867002611f204bc0031019020e27889ad0b96184c096852502361b5a00fc097025a1494277898b003e020c267830b004a013407985770de218d41ea83f308a22c0204bc52509de133c04b8025096a118c3688b98810713bc29280b90a4a020c2e383e109de025c04c8ba8810713bc29284cf004a10cc22b8b9a803f000c292801f015e1f8c0a884ef01ce133c041810f000613bc29280e70b96219c04b81f70d16171c13682570d31020e012832b06a6158c058401f8a4a13bc2678025003e0cac1a9831b096a020a00fc0030eaa149427784cf061611342a080ab10ce028c352861114a21a34385801f105d02be00187550a4a13bc267830b012e11342a08b9d105e02bc05d80ab10ce028c35286110d1a1c2c00fc01f072102ee29284ef099e12d401280ba815f12d401280af01770cac1a980b181060c6a057c3c50ad207dc0e9821900860c1c18482dd08ad02ae04b84ef0a4a172c2b540a380060094026855507a9025e2778cc881270a942334091817a0222043c1a503562782040c0030d8101c6268804b099d01a600186fc809f000c668404980061d3c43340358006219c41f8c87006a0eba023c00310ce1f9401283f313b901164108c2901510106001822e805700940264027829e166a001c003015d005e0a984d680130a74090400380060022006c75301e5000e001837d000603cc00b800d04f2000c04d8ab7038622ea00bc00d04f202ac00b8ab7146a044c0888096802f03cc001400d800603cc013800d03ba000c0158055038610d400b8960805700ac0018027001a01340af804106f608d457d82290c4a1ad438986350386280405d40418056000c013800d013629e40f085fb02e900ee0e184d514f213fc0ba402b804e00340ee804d02be000c0c6815d174a189403887130e5618d450087b6804f000c2c78793000613642c8870111be0dec001815f009e034a00bc0410a7d004e166856e8007000c006802702be005c023818b009a07f44b787010e1a237c31985f1035a004c0b086d9105a17ac4144027800600340238017193e20b44b7870d0be2004e02387ed14e2095c41480cb0e95000e0c5802703ba005c026803b000600ac00982eb009213ec0af8afb008a20b44e78266808b0114034873d105620940518715137901a60348513028101a62d8894700d1012600b804503160774026826d04f2057c57d85b50e2a1c6434686230d66039465e80490192028c034c0691221012628980c88027005c0c58027071a00ac02081930006) (ReplayFast.packedGroup 6 0x17c0ae810f10fa201a02fc1070242017a09cc041005e041c02f8121190216c2090c041092a058a017c10700be01042888121029a15cc37c86fb0d6617c4017814b0e92019440c816f0272084c129828f04da0a220b7c519003d052e2b986f90d661bc4499851b0a3205bc26f84dd0a86256c0a5416f8ae61bc44998a8f021900be288814d0ae61bbc4b18163106e152c16689b1005e01ea0b1c5730de22394481810c8243017c08385770de2201c02087350219041e02080150242041c0ae8161934e2092083c015024220a402f80150082041c28885750dee243c00a82e1017a26640bb808c820f146c28c85110e7a20942b984170de21be449986b3100221ec36c865908a613742a181630891017e477804100be041c405887d021e057655c8046820f010408385b080bf144402f880b027702f40c689ee80bf144400a882d0ea201042c781071076202c0a6857302761bdc37786f900be243c4b186b3075e2d5c166845b090a073c0e58177030e066c3fb414d890e254c087413b8a2220b4428875108d615cc37886f70dde1be449988e5121e258c3598b05075e0d445ab82cd090a05dc0c387f714d6061433888a705a904e65ab8b9102b504d6226816e821b24cc32c88e50c2a1b546198b93055d042e47f817302922232008ca9104c60b1403b8011146900be2bb842114321bc4377889f0c6a237c48d861b0c2a00ba074c42506920f5205ec2e1090902562438949008900be0ce80f9005d02363f686d90129016e3978192807b27bc062818d153208a406080e4802b005401e805b058e015427b82c1169205741cf84d111d614e42dd8159012e08a411880bd01c900f602d85ad002a00f41638055026a13dc5a4839f02ba02340b084d10aea144447586f70df6047c52b890f0be21ce440d881d0fd608542818be703360db40bc806b021900f602d80150e761434163805509ee30ac0748b49073e057404688eb0b760564085803d0371042e61f823081d313dc4c580f28137292c4ca405b802a1ebc00a80d30581005600a805b015101f609c824280b7005440c810b002a016c00480450aea1bc449988d30df21acc37789631036002440e802b071e0dec40a840d0052065c0c7405b802a2064085801500b60dec2bb86f70dde243c4b1807d0a6200ac40a8029059a306c31f81770f3e02543f5407d8012207202dc7ff002b042c1bd80f300b601f400a809680fb14c4151809680b703cc1bd810b029a15dc378863501d2005402d8806802b070c00a873b04f20a8c5ee8a3511d614dc548872b02760ba41618bcf046208ac3b7817f01ca01f4591405b821605342bb86ef12c600ac01480f3021605342bb86f1126618d4074873b008a234c015880b0aee1bec2f886f90d661bbc4b186f70d96295c378893301360e3c32c840d1012107c06782cf169a083c26c805b0b52058c1288c0681d3070c015853113a622dc131830b0f6e03a420683d68297058c225405b89b2016a099c44508861b0c1b78162819f15dc3778963075e0b3c37d85f10df21acc3788933019e04cc0a58546831f0b3c0c7820e832f053c4c1410b8216208c08580a9174a065a085c14106f603cc04d81a5014a1d7402088410aee1bbc37d89630be200a427885a91316094428885230a52042c42f811f18f20eca0d2cba501e605040cb8aa10c4a070c069871309e218d45e789f5012e0c2c35a83dd01d228d20cbc141029a15dc37886ef0c6a237c4b1891b07ce027456983b1048603e42f682fe81f30a7c1ea40f581ea0922026c04d01f214a2021c233008506561968a9082bf24c40af4145881a1044420413382663262026c0f5028a1d5c0264145828a133a0c9c4cf0286019a0c8c7b700f5063e17184e683171a841f3809d069e0d442f041838192217449a886283032a441244135935204d45204037894a2a14218818710e6118429d82a11172306401b823082e723fc2d28147152105ae4e78411029205aa02fc327065225a402f416d882229642d8416b828e019a0b1c14f029608f20afc34305aa19d430e80b6819f13e433580cf1406282a0aec46108ce12f43a3415782ee044209ec4170279031e21080c680e3262c038406180c20f92008c3d3002105561e9838c81f70f4c18d404d81f601320a4c3fb009903d607a804c81f303e4026414787f201320a2c3190099050e189804c80f701ec026414186fa013200ec01d0a0904fe24488ec827b144c215401b8036058a09cca8f056104c619280a88043008423c412d8042117a094c3ab0299012e0e1804a824f166404b412380121e2a090c57b015d047639b80c880db29740644043808612c40c3833700da07ec54e4111891e11c2042c86311c20322001c0030109043e001842c8217000c2ab41058006155201cc003007103fe00188ce811b000c04640fd80061bfa07bc00307c503c6001824a81cf000c1fb4075800601d2072c003047d037600187f881ab000c3aa40d380061752065c00310c1032600188668177000c2eb40b1800620f2057c003105d026600187e28107000c42d407f8006214a03ec003098d0116001886c804b000c0048867004a011405280658822011e1c1804c808b000c4178009014a15042f98045003e011c12b85950e0e1c2c34686b3001d011e00183e70daa032c3aa815b04b2165438586b30186))) (q (q (ReplayFast.packedGroup 6 0x41451f89cf004e0264021810e804f032c36182f301aa02c408289cf0f46111404c836f004e010c06e81670342006c0cd803f033e31e42fb82530309007e065846b005601fc06a88e5172623a41c8809900ba0acc04b804301ba043c10a82ff0bee185c33883bb007e02c408281a10c7219044b186b305e61b0c05b8b8c800f002c003804d003e00cc00485770dee00ac378884f0df21acc1798851008a1b0c37d85f10d96014447288e90fba16b462b8819180e09e403589fd0af1014637888e507222e4c37c86b30dde258c31a8837081a245c498800f0cf20f52019c04d001600ac2bb86f10df21acc17988e507220acc5828b93120618d417280330c5e19ec2078078809b002c00480151052001c415848b0aee1bec2f886f90d661bdc365800b005616b4416804d029e30f412a84450d86301c209806a809b005400580070aee1bc437c86b3105a20a401589330e7a20ac245865905e61bc437c86b30dee295c499804d09ba0dac28b807c809b1bdc36586f10c6a056c0c2862b05c613e4075846f053e0f6a00bc40d0052065c06782cf169a143a003c01f001600ac235804d000e15dc37886ef0df223944b186b305e6005c1dd8836800f0134005801f001214c40a685770de2239437c86b30dde258c49980510cb215dc37888e5172624cc010800680a311ac01582f3002e0eec41d404d802a007c414801500160134004882c809b15dc37789630dee243c015804d18360b3401483bb104901360bb81870119007e00580150012007c40040238d860e4420680291262003c337401f8e6a201c2bb86f11266049c40580018cb2000200cc6f90d661bbc4b186f111ca20e4179801787220e4c2068029026e1e8c285815e8017005400b804d004602bc0528411003e01fc0058411003202a2005c4f10e2a1c4c346863507220f54156830b08c212dc005401989e216c42da851104da0064038401f814a03542a080a90822007c389871900b600ca00fc41106ae0f9c2da80330cba1ab45b084450886007c14680c300a22c14344808b00b1008e02f804d002e13c400a85770de2239403b883307220ab40f685770de2239441988e90fce0e445c986f90d660bcc3ae86f70d96243c4998857160a0acc4118023006723941c882b3065e00ca011c75d028a103c03a80d710be008c3fe407780ee0132038c071030101de2bb86ef11be104437c86b30de218d41ab8b61088a045c0a780a680eb148c05c405f812e017c00b801500ee013400b8541002a15dc37788df10020d5c208807480ef20cc2bb86f111ca0e441568b9a80eb00ec1db405f809a005c00a80971022150420885770dde200440383b5024a0eda026c01700ee02a400b804d00ee011c2bb86f90d661bbc4b188df1046321440a807b19ba206c5df881b0e72205407f8415059e0b94112404d8ffe005c2788075002e13c4026805e81432e4c24585770dde237c37b86cb0de224cc2148225055e0b940b4835480f701dc291804700f6321407f82cd136101de278804d00be01d60a18bcf00f5017e548819080b71acc179403b882204bc1ab891f11e200ce4728635072602841ec402f8daa030c22481510311005e00a804101a600bc06580af002e00cc27b88c70b4600ec0858261152210440b588af067216c409a8099179e01dc05880d7012d00ee01780a8806700bc0198083002e005405780cb01aa010403f8045007601d42d887150e261c5c0b686650d1a1b2409f863514ae1c8c1cb83d5169a0a1c0748109053e1d8201dc03b00ca010201dc02f0066020c03f8045002e005405780cb01aa0104058810513f60b3c51f813d0d1a2c1433282870d9211a2019c0d300be02d406387130c6a1c5431e802f00fe11ac065804100ea0f5402d830b0066043c06e821502ce066c05489ef02ee00ea03ac02f00e9005e069851101c6005a063c017008216c405ac02f0082104403ac0d301c1016e20887130c6a0f5438a896b01aa02c415e8ad2802f00bc03f80150196034c02085110a26146428d80ed018e1c543898635002e09b413880a90ea6016a00bc041005e020c0658075008e0f5418582e1017a266409d801680eb18f404180b1122a0b3404b848502ee02d403a40c78082034c01780ed005e032c020851b0a32144400a810704da09c4054862500b7016c4f780af0162273c063849280b7278c02d826301e9041e2da804081db1044070c107015100be06980e101c614440b28487002a15d437d85f10de2239427b85a3118e046c128802f008203b455c810b1026207439c82651726071c0eb89f50d7214fc09881e9069a30d2071c4f70b46231c08d84d1099e075c457806681c300bc0228041002a15d4378893311a6048407080e3021a213c50b8575083a106c37888e517261bec2f886ef11be1bdc52b85b3168e04e40a3c36f186904e616583df1322094c17a410d802a010401780450242038407185750de224cc46986ef11be0432071cab90aea1bbc46f804702c1038602285750de224cc46986fb0be21bbc46f86f70d9620b44288859142e237447285b3168e03840718b93160a0e22090c015008200bc02285750de224cc46986ef11be2e0c0908513021a213a090c041005e00545c180d310a221641da881d020f1a140a4814715221e5a017c0d3005e017e2518164805f23bc020802f0272) (ReplayFast.packedGroup 6 0x5a010c00100aa000a006c6f90d661bbc46f84110b620f9c0928b610229000e00680250006003e6148018800700340018c29003e15042bb86f10dde237c4b186f90d662d1c010889911ca0144026800f005d00862bb86ef11be00ec023400d973a0006006806d0002121c022803500e50006008807f001a010c03680cb09b600041c7821701ba00d4065805b01060084081405b8086221438086330e12295c38386c90cca136c2d08a050152016c0518321053a19dc06f405b8e421f54670812b00b501b6004800d8022010c2f98001002202941bd81050b6a16c4054826d0a220032002c005030501ae0028084804b00140124069800a01a2001c0050005018e002849c80bf001432a405d800a03f202dc00501ed0166002806280af00143484051800a321a027c005174d01360028056809700143ac4049800a203a021c005019100d600280ba806700143f2402d800a20c2014c00510c5007e002885c803300144354017800a20fa00ac0050ff500460028015000a004400f801710ba28a40048858802f001400f802b00020e3c245802d0aea1bc437b86ef0df224cc4828a5712c61acc469801910c60a1c1bd801702310066245802d0aea1bc449988d3003e00ac24585750de2241437b86cb00521644442881d0b2a182c128883b0032013405f402d8012007e008801f11e200142f4885c803f0014000848b0aea1bc448280ef091615d437788df0dee1b2c0f8896301560dec00f402989ca286a00fc00510d61d6441f8035013a0eca00cc80b09b60d02008c01900560044298801f0052121c23e8ad1059a00b441b4029800a004454a401f800a004400c800910a221540788cb280230044514801e80430014037827d009d007e00280110a8200640108033000a21c43778963005620fc01482cd003d00ce05d825c8043001400888710de200640248531005613641c084d1061600841dd81530179008600286350d4e20fa00fc0051836061c40740118032007c0108033195e1d4401584e50a620254008883a8067002400c40219966007e00280190012218a00cc0050032007c4358a2910ad007e00f801908d600040198a2906f620dc2bb88ef0de21bbc31a8963004100ce00280190002215443886ef11be001420880da804310440108028804f001441040198032007e0a080008033006400f812310c9007e2bb8a67003215dc00288630dde007c002896311be10843508c9b0a2209b44078187090228cc118402181f2062a00cc01910ae21442358c27106e10842bb8125076e1bba00cc019000a21ac3fe8a6717a9006600c8caf000a0064024401f984e20fa00cc01909ca32cc08784990aee1cc4613860b0fdd0066002886300da0bdc2ba88210de21bdc37c86fb1266243c35985f10042007c00c814f1279007e002801f101d00861948454803f00143fd806d09b2071c5398a6b02ea09b40bb8a790a4612145f980e6803300143ac845a8023182c2bb40018022000403f8019008a032c00280c9015e020c26d8bdb0b221c1c332868d123a0f440054019800a000403f80c90022032c26d80af0b221c1c34688e9013229c406e8043012d0006002801104d2001400a8c29000a004408e80810de2218c3ac89330001004600280110049004e00280a50192041400980b08023001400180050022005661488548023002400a8011000a15dc37788df0de223943ac886b10ba2d1c36a80a0802b30a42bb86f90d661bc447286ef0a822c14613800510d6258c46f8c87107e015c1f3891b005d00462bb86f1120a097c16988e500420e42005c393015d001e20b889f0aee0b3437782ed08f90016002801f0152001c27b800b04f22b6c0138263087e002c00384f7004e09e456d8033003200ac00a80870bbe00440b8897b02a9007e04b8005801600240024019800e2d9c5a484f7001609e40498019156e06545e74019813e08c462e8bfc800b002c2bb86fb0be21be435986ef12c61bdc36586f111ca007c003802b0b5a00145c988f511d2240c179821f07220ab402880590d86012c0f4820d18f20a3c13681f502221f7c00c8b49018227f40ac88cc80b3002c003802b002a20743f0827909ee2d246158461010e05642ef823101820552028c2f310162024361804b091e301a002c00b000e00ac00a882b105a2004409827909ee30ac002882502aa04dc0598089046208ac07281a303522d9a002c9ef02020a8c002851102ae25ea01bc41f0766089403584750c6e2cac0bd4033800e002c27b8531006e2ec200fc5770de2239400f8391055a00ca025c2af00d61efa019c007001613dc298809b1691007e00f80071712002a00fc00b002a15dc3778963000e00ac412840d075e0b342518896800f002c0048015001600ac003807f003e032c0228097015e16b4019863b0cba1a5c35686c705e61b0c0258051029e30f412a80ad052d0146065802b05e6020c01586c301aa16b4054804d161e102c345844303d20dbc035855102650136288847102ee27aa025c02b0d860bcc06a80b1020a273c51f81370f4602a404c80b306de09e4115823107be08cc0bb80dd02ce066a019c015000e01fc00f80cb010602bc06a893311ca0a1c5c98b050722066415982e4804f1c945ee808f009623ac267401f8016001c00a8009005602bc03f801f0c76197435680970776)) (q (ReplayFast.packedGroup 5 0x95c00940018016025c00080030016032c021800701ba0854006865d18c609b401e8004801b002c2f48042800f002c00280070151002e61480030052002c24d8015001a005c2bb86ef12c600440248005001e009a005cc29009230a4005802d0006003400b85770df21acc37789630de223940148011089a0014235801b0032008c015401b9852000c00680170aee1bbc4b188df0dee243c0148011000a11ac30d80d10c2a009c1128637001e005410a817d1852002c0068017000615dc37788df0052185430d80d1044a17e437888e500ae00fa007c431030e21cc52782cd1145003661480491852000c0148005001e00341dd8018801f126c43e8014801b30a4005802d000600a4008800508d615d437b86ef121e237c30a8027000e005410a804710ee0d5c0cf82250bea18dc0be8997007d002e00880550009002613c8531001d001e2188873149e0312002c005012e001c002c005001a006c04180030196010c015801d091200244b787070d1a002a00ec00d003602c404180030196010c12b800512de1c1c38686c90be202a413c800f0a2223ac08f870f180e11bc1688038801f000c0344009800a0034000800901510036002802b00060044226800f1852012c00f8029005a123c43786f10dee1bbc4728a5712c6076400d8017083e2e4c00e825104a6009c13c8069156e14444758091023e013c0068476803b000c6148029000a007c437802b0036005c3778963091e1bec2f886f70d96012c2d6802704f201a4475811f180e00da007c00500220024007802680370014001803514b5003e00280110012206c01080050022006c004c27900560dfc07982a3156e28d429b8059022603ec00440058006010400280cb0106144c02182570026019402e4005800a001e6148048800b001c0028003008204a42bb86f10dee1bbc37c86fb11ca295c46f892f0be232f40078c2900be00a4031802d0daa18545f38c8317262db41a6400f800615dc37c892f0dde237c0208c29003e017c014802d00661b5430a889901b2067c5a54005800a001e6148003000e0102002c01d019a000c020837b004a012c00f802900c600b400a8577091e238c00286f10dee051c1378271083623944878243033e2e4c0074025800600940188cb2804b000c3fa87f70043123c659401d8006010406b8c29000d002e08280b1015e010c06a839100162e4c00e879b06420a74096401d89c2138c029866d057224c42f1801c8037000c40e400f803608440c2400d8652111a004c06100cd001e028806a8007002400180210049000e0078003000e11ac2a0800d0aed001e00780010006127c6148047000e) (ReplayFast.packedGroup 1 0x16025c0058001014a000c0048004800700140058001014a000c01a8102800316b4000800b0086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314427 : (runProg 6 (evenMask 217) (s2314427,get4 s2314427 0) p2314427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h25 h26 h28 h32 h44 h46 h48 h58 h59 h64 h90 h100 h113 h117 h122 h123 h125
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u105 := (R (R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
  have good : Claims4 f s2314427 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4066 u27 27),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u71 Z1150 71),(R Z2376 u112 112),Z3375⟩,⟨(R u71 Z312 71),Z1579,(R Z2643 u113 113),Z3689⟩,⟨(R Z631 u69 69),(R u100 Z1847 100),Z2790,Z3873⟩,⟨Z928,(R u121 (R u105 Z2100 105) 121),Z3097,Z3961⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4088 u29 29),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u26 (R u25 Z1277 25) 26),Z2394,Z3433⟩,⟨(R u105 (R u65 Z412 65) 105),(R u65 Z1670 65),Z2675,Z3733⟩,⟨(R u7 Z688 7),(R u6 Z1912 6),(R Z2829 u53 53),Z3897⟩,⟨(R Z977 u28 28),(R u105 Z2150 105),Z3204,Z3981⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4131,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1456,(R u48 Z2444 48),Z3514⟩,⟨Z510,Z1727,Z2691,Z3782⟩,⟨(R u71 Z729 71),(R u7 Z1962 7),Z2859,Z3919⟩,⟨(R u117 Z1045 117),Z2252,(R (R Z3258 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4162,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1516,(R (R Z2588 u113 113) u122 122),Z3617⟩,⟨Z575,(R u100 Z1780 100),Z2767,Z3827⟩,⟨Z845,(R u71 Z2002 71),Z2899,Z3939⟩,⟨(R u70 Z1100 70),Z2304,Z3321,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4071 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1156 71),(R Z2381 u112 112),Z3382⟩,⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1589 32),Z2648,Z3707⟩,⟨(R u6 Z638 6),(R u100 Z1851 100),Z2794,Z3877⟩,⟨Z935,(R u121 (R u105 Z2107 105) 121),(R (R Z3101 u122 122) u123 123),Z3967⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4116,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1370 u89 89) u123 123),Z2399,Z3439⟩,⟨(R u26 Z437 26),(R u105 (R u65 Z1681 65) 105),(R u100 Z2679 100),Z3756⟩,⟨(R u7 Z697 7),(R u6 Z1924 6),(R u117 Z2836 117),Z3901⟩,⟨Z986,(R Z2169 u122 122),(R (R Z3209 u122 122) u125 125),(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4137,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3564⟩,⟨Z522,Z1736,(R u117 Z2729 117),Z3787⟩,⟨Z739,(R u7 Z1971 7),Z2875,Z3925⟩,⟨(R u6 Z1069 6),(R u100 Z2263 100),Z3291,Z4011⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4166,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1530 u90 90) u96 96),(R Z2593 u122 122),Z3632⟩,⟨Z580,Z1798,(R Z2776 u53 53),Z3831⟩,⟨(R u26 Z863 26),Z2011,Z2908,Z3943⟩,⟨Z1110,Z2311,Z3331,(R Z4033 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4076 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1176,(R u48 Z2385 48),Z3388⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2654,Z3713⟩,⟨(R Z656 u46 46),(R u117 Z1884 117),Z2806,Z3881⟩,⟨Z945,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4121,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1374 u89 89) u123 123),Z2424,Z3446⟩,⟨(R Z472 u90 90),Z1699,(R u100 Z2683 100),Z3761⟩,⟨(R u7 Z704 7),(R u70 Z1941 70),(R u117 Z2843 117),Z3905⟩,⟨Z1001,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3995⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4149,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1481,(R (R Z2562 u49 49) u58 58),Z3570⟩,⟨Z529,Z1763,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3799⟩,⟨(R u48 (R u32 Z758 32) 48),(R u7 Z1978 7),(R Z2883 u64 64),Z3931⟩,⟨(R u6 Z1077 6),(R Z2272 u112 112),(R (R Z3313 u96 96) u112 112),Z4015⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u32 Z1544 32),(R (R Z2616 u49 49) u59 59),Z3644⟩,⟨Z609,(R u100 Z1835 100),(R u117 Z2781 117),Z3859⟩,⟨(R Z892 u90 90),(R Z2034 u36 36),Z3052,(R Z3949 u27 27)⟩,⟨(R u7 Z1127 7),(R Z2326 u125 125),Z3339,Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4083 u29 29),Z35,Z35⟩,(R Z1210 u96 96),(R u48 Z2389 48),Z3425⟩,⟨(R u65 Z396 65),Z1640,Z2662,Z3719⟩,⟨(R u70 Z673 70),(R u117 Z1895 117),Z2814,Z3885⟩,⟨(R Z972 u28 28),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4126,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1421,(R Z2430 u112 112),Z3508⟩,⟨(R (R Z500 u9 9) u27 27),(R Z1716 u36 36),(R u100 Z2687 100),Z3775⟩,⟨(R u71 Z721 71),(R u70 Z1949 70),(R u117 Z2847 117),(R Z3911 u29 29)⟩,⟨(R u117 Z1037 117),(R u105 Z2209 105),Z3245,Z4001⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4154,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1496 32),(R Z2567 u58 58),Z3613⟩,⟨(R (R Z553 u28 28) u44 44),(R u100 Z1774 100),Z2753,Z3823⟩,⟨(R u65 Z821 65),(R u71 Z1994 71),Z2888,Z3935⟩,⟨(R u70 Z1093 70),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3317,Z4022⟩⟩,⟨⟨(R u71 Z308 71),Z1573,(R (R Z2620 u49 49) u59 59),Z3663⟩,⟨Z622,(R u100 Z1840 100),(R u117 Z2785 117),Z3863⟩,⟨Z905,(R Z2061 u112 112),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3957⟩,⟨(R u71 Z1142 71),Z2363,Z3353,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R Z4067 u27 27),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17)⟩,(R u71 Z1152 71),(R Z2377 u112 112),Z3376⟩,⟨(R u71 Z313 71),(R Z1581 u96 96),(R (R Z2644 u113 113) u123 123),Z3690⟩,⟨(R Z632 u69 69),(R u100 Z1848 100),Z2791,Z3874⟩,⟨Z929,(R u121 (R u105 Z2102 105) 121),Z3098,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4089 u29 29),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2395,Z3434⟩,⟨Z421,(R u65 Z1673 65),(R u100 Z2676 100),Z3735⟩,⟨(R u7 Z691 7),(R u6 Z1915 6),(R u117 Z2833 117),Z3898⟩,⟨Z979,(R u105 Z2152 105),(R (R Z3205 u122 122) u125 125),Z3982⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4133,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1457,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3515⟩,⟨Z512,(R u100 Z1730 100),(R u100 Z2692 100),Z3783⟩,⟨(R u71 Z730 71),(R u7 Z1965 7),Z2862,Z3920⟩,⟨(R u117 Z1048 117),(R u100 Z2257 100),(R (R Z3259 u123 123) u125 125),Z4008⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4163,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1517,(R (R Z2589 u113 113) u122 122),Z3618⟩,⟨Z577,Z1784,Z2768,Z3828⟩,⟨(R u26 Z856 26),(R u71 Z2003 71),Z2902,Z3940⟩,⟨(R u70 Z1102 70),Z2306,Z3323,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4073 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1163,Z2382,Z3384⟩,⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1590 32),Z2649,Z3708⟩,⟨(R u6 Z641 6),Z1852,Z2796,Z3878⟩,⟨Z937,(R u121 (R u105 Z2109 105) 121),(R (R Z3102 u122 122) u123 123),Z3968⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,(R (R Z1371 u89 89) u123 123),Z2401,Z3441⟩,⟨(R u26 Z440 26),(R u105 (R u65 Z1684 65) 105),Z2680,Z3758⟩,⟨(R u7 Z700 7),(R u70 Z1935 70),Z2837,Z3902⟩,⟨Z992,Z2170,(R Z3210 u122 122),(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4138,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1478 u125 125),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3566⟩,⟨Z526,Z1744,(R u117 Z2730 117),Z3789⟩,⟨(R u48 (R u32 Z749 32) 48),(R u7 Z1974 7),Z2878,Z3926⟩,⟨(R u6 Z1073 6),(R u100 Z2264 100),Z3292,Z4012⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4167,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1533 u90 90) u96 96),Z2594,Z3633⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R u100 Z1827 100),(R Z2777 u53 53),Z3832⟩,⟨Z875,(R u48 Z2013 48),Z2909,Z3944⟩,⟨(R u7 Z1116 7),(R u105 Z2313 105),Z3333,(R Z4034 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4079 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1178 32),(R u48 Z2386 48),Z3390⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u32 Z1611 32) u64 64),Z2656,Z3715⟩,⟨(R u70 Z667 70),(R u117 Z1886 117),Z2811,Z3882⟩,⟨Z947,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4122,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1409,Z2425,Z3454⟩,⟨Z474,Z1701,Z2684,Z3762⟩,⟨(R u7 Z706 7),(R u70 Z1944 70),(R u117 Z2844 117),Z3906⟩,⟨Z1002,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3996⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4150,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2563 u49 49) u58 58),Z3606⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1768 u36 36),(R (R u117 Z2750 117) u125 125),Z3810⟩,⟨(R (R Z789 u96 96) u112 112),(R u71 Z1988 71),(R Z2884 u64 64),Z3932⟩,⟨(R u70 Z1086 70),Z2276,(R (R Z3314 u96 96) u112 112),(R Z4017 u27 27)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1560 u27 27) u29 29),(R Z2617 u49 49),Z3645⟩,⟨Z612,(R u100 Z1836 100),(R u117 Z2782 117),Z3860⟩,⟨(R Z896 u90 90),(R u100 Z2038 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3950 u27 27)⟩,⟨(R u7 Z1129 7),Z2360,Z3341,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4084 u29 29),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1213 u96 96),(R u48 Z2390 48),Z3427⟩,⟨(R u105 (R u65 Z403 65) 105),(R u1 Z1644 1),Z2665,Z3721⟩,⟨(R u70 Z679 70),(R Z1900 u69 69),Z2815,Z3886⟩,⟨(R Z973 u28 28),(R u105 Z2145 105),Z3198,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4128,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1422 u90 90) u96 96),(R Z2431 u112 112),Z3509⟩,⟨Z503,(R u100 Z1720 100),Z2688,Z3776⟩,⟨(R u71 Z723 71),(R u70 Z1951 70),Z2849,(R Z3912 u29 29)⟩,⟨(R u117 Z1039 117),Z2214,Z3246,Z4002⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4155,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1497 32),Z2579,Z3614⟩,⟨Z560,(R u100 Z1775 100),Z2764,Z3824⟩,⟨(R u65 Z824 65),(R u71 Z1997 71),Z2890,Z3936⟩,⟨(R u70 Z1095 70),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3318,Z4023⟩⟩,⟨⟨(R u71 Z309 71),Z1575,Z2639,Z3665⟩,⟨Z625,(R u100 Z1841 100),(R u117 Z2786 117),Z3864⟩,⟨(R (R Z919 u17 17) u27 27),(R u121 (R u105 Z2093 105) 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3958⟩,⟨(R u71 Z1144 71),Z2365,Z3357,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4068 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1153 71),(R Z2378 u112 112),Z3378⟩,⟨(R u71 (R Z314 u69 69) 71),(R Z1584 u96 96),(R (R Z2646 u113 113) u123 123),Z3692⟩,⟨Z633,(R u100 Z1849 100),Z2792,Z3875⟩,⟨Z931,(R u121 (R u105 Z2104 105) 121),(R (R Z3099 u122 122) u123 123),Z3965⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4113,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1353,Z2396,Z3436⟩,⟨(R u26 Z433 26),(R u105 (R u65 Z1675 65) 105),Z2677,Z3737⟩,⟨(R u7 Z694 7),(R u6 Z1918 6),(R u117 Z2834 117),Z3899⟩,⟨Z981,Z2154,(R (R Z3206 u122 122) u125 125),(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z188,Z4134,Z188,Z188⟩,Z1468,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3546⟩,⟨Z516,(R u100 Z1731 100),(R u100 Z2693 100),Z3784⟩,⟨(R u71 Z732 71),(R u7 Z1967 7),Z2863,Z3921⟩,⟨(R Z1051 u69 69),(R u100 Z2258 100),(R (R Z3260 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4164,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1528 u90 90) u96 96),(R (R Z2591 u113 113) u122 122),Z3619⟩,⟨Z578,Z1786,Z2770,Z3829⟩,⟨Z858,(R u71 Z2004 71),Z2906,Z3941⟩,⟨(R u70 Z1103 70),(R u105 Z2307 105),Z3327,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1172 32),(R u48 Z2383 48),Z3385⟩,⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1595 32),Z2651,Z3710⟩,⟨(R u6 Z647 6),(R (R Z1875 u5 5) u53 53),Z2797,Z3879⟩,⟨Z939,(R u105 Z2112 105),(R Z3103 u123 123),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4119,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1372 u89 89) u123 123),Z2420,Z3443⟩,⟨Z460,Z1693,(R u100 Z2681 100),Z3759⟩,⟨(R u7 Z701 7),(R u70 Z1938 70),Z2840,Z3903⟩,⟨Z998,Z2188,Z3211,Z3993⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4139,(R u6 Z258 6),(R u6 Z258 6)⟩,(R (R Z1479 u89 89) u125 125),Z2541,Z3568⟩,⟨Z527,Z1746,(R u117 Z2736 117),Z3791⟩,⟨(R u32 Z751 32),(R u7 Z1976 7),(R Z2880 u64 64),Z3927⟩,⟨(R u6 Z1074 6),Z2265,Z3295,Z4013⟩⟩,⟨⟨(R u7 Z287 7),Z1534,Z2613,Z3641⟩,⟨(R (R Z602 u5 5) u9 9),(R u100 Z1828 100),(R Z2778 u53 53),Z3854⟩,⟨Z878,(R u48 Z2019 48),Z2910,Z3945⟩,⟨(R u7 Z1118 7),(R u105 Z2315 105),Z3335,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4080 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1181 32),(R u48 Z2387 48),Z3422⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2658,Z3716⟩,⟨(R u70 Z668 70),(R u117 Z1890 117),Z2812,Z3883⟩,⟨Z950,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4123,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1410,Z2427,Z3458⟩,⟨Z481,Z1710,(R u100 Z2685 100),Z3763⟩,⟨(R u71 Z717 71),(R u70 Z1946 70),(R u117 Z2845 117),(R Z3909 u27 27)⟩,⟨Z1003,(R (R Z2195 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3997⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4151,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 (R u26 Z1493 26) 32),(R (R Z2565 u49 49) u58 58),Z3610⟩,⟨(R (R Z551 u28 28) u44 44),(R Z1769 u36 36),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3816⟩,⟨(R (R Z790 u96 96) u112 112),(R u71 Z1991 71),(R Z2885 u64 64),Z3933⟩,⟨(R u70 Z1089 70),(R (R (R Z2297 u41 41) u46 46) u61 61),(R (R Z3315 u96 96) u112 112),(R Z4018 u29 29)⟩⟩,⟨⟨(R u71 Z302 71),Z1571,(R (R Z2618 u49 49) u59 59),Z3651⟩,⟨Z616,(R u100 Z1837 100),(R u117 Z2783 117),Z3861⟩,⟨(R Z897 u90 90),(R u100 Z2043 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3951 u29 29)⟩,⟨(R u7 Z1130 7),Z2361,Z3351,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4086 u29 29),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u26 (R u25 Z1274 25) 26),(R u48 Z2392 48),Z3430⟩,⟨(R u65 Z405 65),(R u1 Z1647 1),(R Z2673 u36 36),Z3722⟩,⟨Z682,Z1905,Z2823,Z3895⟩,⟨(R Z975 u28 28),(R u105 Z2147 105),Z3199,Z3979⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R (R Z1423 u90 90) u96 96),(R Z2432 u112 112),Z3510⟩,⟨Z506,(R u100 Z1721 100),(R u100 Z2689 100),Z3778⟩,⟨(R u71 Z726 71),Z1952,Z2850,Z3917⟩,⟨Z1041,(R Z2221 u123 123),Z3247,Z4003⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4156,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u26 Z1499 26),Z2583,Z3615⟩,⟨Z563,(R u100 Z1777 100),Z2765,Z3825⟩,⟨(R u65 Z830 65),(R u71 Z1999 71),Z2893,Z3937⟩,⟨(R u70 Z1097 70),(R (R Z2302 u41 41) u61 61),Z3319,Z4025⟩⟩,⟨⟨(R u71 Z310 71),Z1576,(R (R Z2641 u113 113) u123 123),Z3666⟩,⟨(R Z627 u69 69),(R u100 Z1843 100),(R u117 Z2787 117),Z3866⟩,⟨(R (R Z924 u17 17) u27 27),(R u121 (R u105 Z2096 105) 121),Z3095,Z3959⟩,⟨(R u71 Z1146 71),Z2372,Z3372,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4070 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1155 71),(R Z2379 u112 112),Z3380⟩,⟨Z315,(R Z1585 u96 96),Z2647,Z3696⟩,⟨(R u6 Z635 6),(R u100 Z1850 100),Z2793,Z3876⟩,⟨Z933,(R u121 (R u105 Z2106 105) 121),(R (R Z3100 u122 122) u123 123),Z3966⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4114,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1365,Z2398,Z3437⟩,⟨Z434,(R u65 Z1679 65),Z2678,Z3739⟩,⟨(R u7 Z695 7),(R u6 Z1921 6),(R u117 Z2835 117),Z3900⟩,⟨Z985,Z2161,(R (R Z3207 u122 122) u125 125),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4136,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1476 u89 89) u125 125),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3563⟩,⟨Z519,(R u100 Z1733 100),Z2695,Z3786⟩,⟨Z735,(R u7 Z1968 7),Z2869,Z3922⟩,⟨Z1057,Z2259,(R (R Z3263 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4165,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1529 u90 90) u96 96),(R (R Z2592 u113 113) u122 122),Z3620⟩,⟨Z579,Z1789,Z2771,Z3830⟩,⟨(R u26 Z860 26),Z2005,Z2907,Z3942⟩,⟨Z1105,(R u105 Z2309 105),Z3328,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4075 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1174 32),(R u48 Z2384 48),Z3386⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2652,Z3712⟩,⟨(R u6 Z650 6),(R u117 Z1881 117),Z2805,Z3880⟩,⟨Z942,Z2117,Z3158,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4120,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1373 u123 123),Z2422,Z3445⟩,⟨(R Z471 u90 90),Z1698,Z2682,Z3760⟩,⟨(R u7 Z703 7),(R u70 Z1940 70),Z2841,Z3904⟩,⟨Z1000,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3231,Z3994⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4147,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1480 u89 89) u125 125),Z2554,Z3569⟩,⟨Z528,Z1760,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3792⟩,⟨(R u48 (R u32 Z755 32) 48),(R u7 Z1977 7),(R Z2881 u64 64),Z3928⟩,⟨(R u6 Z1076 6),(R u100 Z2269 100),Z3301,Z4014⟩⟩,⟨⟨(R u7 Z294 7),(R u32 Z1543 32),(R (R Z2615 u49 49) u59 59),Z3642⟩,⟨(R (R (R Z606 u5 5) u9 9) u29 29),(R u100 Z1830 100),(R u117 Z2780 117),Z3858⟩,⟨Z884,(R u48 Z2025 48),Z2911,Z3946⟩,⟨(R u7 Z1120 7),(R u105 Z2320 105),Z3337,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4081 u29 29),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1186,(R u48 Z2388 48),Z3424⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2660,Z3718⟩,⟨(R u70 Z670 70),(R u117 Z1892 117),Z2813,Z3884⟩,⟨Z951,(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4125,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1411,(R Z2429 u112 112),Z3501⟩,⟨(R (R Z495 u9 9) u27 27),(R Z1715 u36 36),Z2686,Z3764⟩,⟨(R u71 Z720 71),(R u70 Z1947 70),(R u117 Z2846 117),(R Z3910 u27 27)⟩,⟨Z1035,(R (R Z2196 u41 41) u59 59),(R (R Z3236 u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4152,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 (R u26 Z1494 26) 32),(R (R Z2566 u49 49) u58 58),Z3611⟩,⟨(R (R Z552 u28 28) u44 44),(R u100 Z1773 100),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3817⟩,⟨(R (R Z791 u96 96) u112 112),(R u71 Z1993 71),Z2887,Z3934⟩,⟨(R u70 Z1091 70),(R (R Z2298 u41 41) u46 46),(R (R Z3316 u96 96) u112 112),Z4021⟩⟩,⟨⟨(R u71 Z303 71),Z1572,(R Z2619 u59 59),Z3661⟩,⟨Z618,(R u100 Z1839 100),(R u117 Z2784 117),Z3862⟩,⟨Z898,(R u100 Z2049 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3952 u29 29)⟩,⟨(R u71 Z1139 71),Z2362,Z3352,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4087 u29 29),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u26 (R u25 Z1275 25) 26),Z2393,Z3432⟩,⟨(R u105 (R u65 Z409 65) 105),(R u1 Z1653 1),Z2674,Z3724⟩,⟨Z686,(R u6 Z1909 6),Z2824,Z3896⟩,⟨(R Z976 u28 28),(R u105 Z2148 105),Z3200,Z3980⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4130,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1427 u90 90) u96 96),(R Z2433 u112 112),Z3512⟩,⟨Z507,(R u100 Z1722 100),(R u100 Z2690 100),Z3780⟩,⟨(R u71 Z727 71),Z1958,Z2857,Z3918⟩,⟨(R u117 Z1043 117),(R u100 Z2251 100),Z3257,Z4004⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4157,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u26 Z1500 26),Z2586,Z3616⟩,⟨Z574,(R u100 Z1778 100),Z2766,Z3826⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z2000 71),Z2896,Z3938⟩,⟨(R u70 Z1099 70),(R u105 Z2303 105),Z3320,Z4026⟩⟩,⟨⟨(R u71 Z311 71),Z1578,(R (R Z2642 u113 113) u123 123),Z3670⟩,⟨(R Z628 u69 69),(R u100 Z1846 100),(R u117 Z2788 117),Z3868⟩,⟨Z926,(R u121 (R u105 Z2098 105) 121),Z3096,Z3960⟩,⟨(R u71 Z1148 71),Z2374,Z3373,(R (R Z4063 u27 27) u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314427 ok2314427)
