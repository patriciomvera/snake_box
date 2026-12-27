import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140202699579551) (lf 57349) (lf 57349)) (node (lf 10330573028832560988168) (lf 69827243630651) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 450613) (lf 3539287) (lf 450613) (lf 450613)) (lf 120410416439435)) (node (node (lf 40133852209157) (lf 62129454243881) (lf 40133852209157) (lf 40133852209157)) (node (lf 14966841503) (lf 9445881518900173848766) (lf 14966841503) (lf 14966841503)) (node (lf 16711622839) (lf 3162491) (lf 16711622839) (lf 16711622839)) (lf 114912858284177)) (node (node (lf 42334217805837) (lf 69826572574767) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 3211543) (lf 127005875364007) (lf 127005875364007)) (lf 34638307647519) (lf 9076798002144061472918)) (node (node (lf 149534722342924) (lf 1117027413064843444) (lf 149534722342924) (lf 149534722342924)) (node (lf 11068316684945203691532) (lf 3506485) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 43435608825863) (lf 68725718605901))) (node (node (node (lf 4630683653) (lf 15101321425) (lf 4630683653) (lf 4630683653)) (node (lf 102815008776331) (lf 1144052860663447738) (lf 102815008776331) (lf 102815008776331)) (node (lf 3557072917) (lf 3490145) (lf 3557072917) (lf 3557072917)) (lf 121509793849541)) (node (node (lf 110511187370117) (lf 1925227) (lf 110511187370117) (lf 110511187370117)) (node (lf 1843353) (lf 17249018081) (lf 1843353) (lf 1843353)) (node (lf 4228341787) (lf 3408255) (lf 4228341787) (lf 4228341787)) (lf 745557)) (node (node (lf 6346382602072256233604) (lf 132507192058031) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920940896786378440740) (lf 3473693) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 140200551866527) (lf 66526963769369)) (node (node (lf 46731190542357) (lf 140204444672215) (lf 46731190542357) (lf 46731190542357)) (node (lf 61027123585067) (lf 3277119) (lf 61027123585067) (lf 61027123585067)) (lf 127007083520135) (lf 139103053766861))) (node (node (node (lf 1543577607) (lf 7047258149) (lf 1543577607) (lf 1543577607)) (node (lf 51129237020685) (lf 16980598973) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228325431) (lf 3178857) (lf 4228325431) (lf 4228325431)) (lf 61029271330891)) (node (node (lf 2885804043) (lf 16846250155) (lf 2885804043) (lf 2885804043)) (node (lf 10773348927599370608644) (lf 3416479) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 9224227824150619963546) (lf 2031736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852433429)) (node (node (lf 43432789794827) (lf 202317723713640) (lf 43432789794827) (lf 43432789794827)) (node (lf 828759099802157192) (lf 3326247) (lf 828759099802157192) (lf 828759099802157192)) (lf 1515697) (lf 136904298930329)) (node (node (lf 17044108140551) (lf 66528440393785) (lf 17044108140551) (lf 17044108140551)) (node (lf 131403519221903) (lf 3424585) (lf 131403519221903) (lf 131403519221903)) (lf 119310502125765) (lf 9298167940976408625308))) (node (node (node (lf 13355835527) (lf 7986864231) (lf 13355835527) (lf 13355835527)) (node (lf 52231030431771) (lf 14093884496544902529086) (lf 52231030431771) (lf 52231030431771)) (node (lf 16577454263) (lf 3195253) (lf 16577454263) (lf 16577454263)) (lf 131405532717199)) (node (node (lf 1155085) (lf 15369609389) (lf 1155085) (lf 1155085)) (node (lf 30239321546759) (lf 3391755) (lf 30239321546759) (lf 30239321546759)) (lf 139100906021021) (lf 5973401623)) (node (node (lf 113810124955787) (lf 68727597867061) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816082649227) (lf 3506477) (lf 102816082649227) (lf 102816082649227)) (lf 11953940565910847266820) (lf 8255135771)) (node (node (lf 963870386017198214) (lf 136905775554745) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11879702701) (lf 3539279) (lf 11879702701) (lf 11879702701)) (lf 43435877294091) (lf 69825364418591)))) (node (node (node (node (lf 1106053) (lf 9371954918371161129118) (lf 1106053) (lf 1106053)) (node (lf 14563877013) (lf 13946297033705294348346) (lf 14563877013) (lf 14563877013)) (node (lf 1499317) (lf 3391835) (lf 1499317) (lf 1499317)) (lf 1053962173398212746)) (node (node (lf 40134926082057) (lf 66528037642341) (lf 40134926082057) (lf 40134926082057)) (node (lf 1302685) (lf 17249067261) (lf 1302685) (lf 1302685)) (node (lf 12416622745) (lf 3277179) (lf 12416622745) (lf 12416622745)) (lf 132505178579145)) (node (node (lf 112709673787531) (lf 61030076637231) (lf 112709673787531) (lf 112709673787531)) (node (lf 1035927981531652230) (lf 3424537) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11732696719070832541742) (lf 53332287348761)) (node (node (lf 9731956873) (lf 69827109511255) (lf 9731956873) (lf 9731956873)) (node (lf 95119232770189) (lf 3473719) (lf 95119232770189) (lf 95119232770189)) (lf 47834057990151) (lf 68725987057749))) (node (node (node (lf 10000343173) (lf 9445746397716005191888) (lf 10000343173) (lf 10000343173)) (node (lf 981871590655615114) (lf 68727732084829) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685090997) (lf 3195235) (lf 12685090997) (lf 12685090997)) (lf 121509793849485)) (node (node (lf 110512261177481) (lf 8255266891) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (node (lf 8254873627) (lf 1179664) (lf 8254873627) (lf 8254873627)) (lf 1794261)) (node (node (lf 7527046286980775231620) (lf 140203773485263) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10920940896786378424328) (lf 3408159) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 140200551768223) (lf 123709622509769)) (node (node (lf 46731190509573) (lf 136905775308983) (lf 46731190509573) (lf 46731190509573)) (node (lf 61027123585039) (lf 3178821) (lf 61027123585039) (lf 61027123585039)) (lf 127008023044231) (lf 139103322218709))) (node (node (node (lf 2617368583) (lf 13134604255219358924836) (lf 2617368583) (lf 2617368583)) (node (lf 10478164980977407000588) (lf 16980353213) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309031) (lf 3211631) (lf 4228309031) (lf 4228309031)) (lf 12322920488879339946054)) (node (node (lf 5033517067) (lf 16175161517) (lf 5033517067) (lf 5033517067)) (node (lf 99517145063557) (lf 3482023) (lf 99517145063557) (lf 99517145063557)) (lf 68723570860061) (lf 16443449557)) (node (node (lf 81605370723237347941498886) (lf 202317723713640) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 58827026571307) (lf 3457321) (lf 58827026571307) (lf 58827026571307)) (lf 1613893) (lf 9150593986187843141784)) (node (node (lf 47830433718279) (lf 66528306077785) (lf 47830433718279) (lf 47830433718279)) (node (lf 131404458746027) (lf 3244363) (lf 131404458746027) (lf 131404458746027)) (lf 119310502125705) (lf 53332690034719))) (node (node (node (lf 7305658333200028598407) (lf 7986798631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551816850382935736334) (lf 115457101795695841518534718) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076653869361651826838) (lf 3342709) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8781650092566125297862)) (node (node (lf 24740957888523) (lf 1080992568731861164) (lf 24740957888523) (lf 24740957888523)) (node (lf 56628003266567) (lf 3326221) (lf 56628003266567) (lf 56628003266567)) (lf 12684992669) (lf 7986667543)) (node (node (lf 113811198697607) (lf 68727329169461) (lf 113811198697607) (lf 113811198697607)) (node (lf 1053944579064430763) (lf 3440943) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 112713432342661) (lf 16846135515)) (node (node (lf 31337759301653) (lf 1153058410315284664) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 3277139) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 123710025195727)))) (node (node (node (node (lf 1089541) (lf 1585320401457348696) (lf 1089541) (lf 1089541)) (node (lf 17044376608779) (lf 140204713140411) (lf 17044376608779) (lf 17044376608779)) (node (lf 1482805) (lf 3211615) (lf 1482805) (lf 1482805)) (lf 51132458639373)) (node (node (lf 110510650499207) (lf 66527500738601) (lf 110510650499207) (lf 110510650499207)) (node (lf 1302673) (lf 17249067249) (lf 1302673) (lf 1302673)) (node (lf 16711622825) (lf 3391869) (lf 16711622825) (lf 16711622825)) (lf 132506252353737)) (node (node (lf 95117487743109) (lf 69826438094895) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727112241189) (lf 3162395) (lf 57727112241189) (lf 57727112241189)) (lf 12819292335) (lf 53332287332425)) (node (node (lf 11879456909) (lf 69826975162423) (lf 11879456909) (lf 11879456909)) (node (lf 11879686309) (lf 3211577) (lf 11879686309) (lf 11879686309)) (lf 12027736546106405347334) (lf 68725987057693))) (node (node (node (lf 11074117765) (lf 194620672491620) (lf 11074117765) (lf 11074117765)) (node (lf 1286173) (lf 14020088513050675216444) (lf 1286173) (lf 1286173)) (node (lf 12685058213) (lf 3342691) (lf 12685058213) (lf 12685058213)) (lf 114912724033677)) (node (node (lf 7379454317793767399558) (lf 1958123) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528894308389) (lf 3252619) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107355) (lf 1376296) (lf 12685107355) (lf 12685107355)) (lf 6241853525)) (node (node (lf 43431850270731) (lf 140203773452463) (lf 43431850270731) (lf 43431850270731)) (node (lf 101716705222823) (lf 3522847) (lf 101716705222823) (lf 101716705222823)) (lf 1564857) (lf 136903762043033)) (node (node (lf 99516339626117) (lf 135805189939383) (lf 99516339626117) (lf 99516339626117)) (node (lf 11142328850567594852366) (lf 3342661) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 48933166964805) (lf 139103053717709))) (node (node (node (lf 4765048839) (lf 16443547845) (lf 4765048839) (lf 4765048839)) (node (lf 10537361549) (lf 69827243663455) (lf 10537361549) (lf 10537361549)) (node (lf 7986405415) (lf 3375473) (lf 7986405415) (lf 7986405415)) (lf 12322920488879339913230)) (node (node (lf 11476770955) (lf 16980517093) (lf 11476770955) (lf 11476770955)) (node (lf 1026919682631073957) (lf 3358983) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723570745373) (lf 14832803989)) (node (node (lf 113809185431691) (lf 16175194289) (lf 113809185431691) (lf 113809185431691)) (node (lf 10994736874783114616842) (lf 3244331) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 55531042054213) (lf 6241869899)) (node (node (lf 47832447049751) (lf 13872496543863466164312) (lf 47832447049751) (lf 47832447049751)) (node (lf 131403384938639) (lf 3375437) (lf 131403384938639) (lf 131403384938639)) (lf 7969930299079227113608) (lf 69825498701903))) (node (node (node (lf 40133315338247) (lf 16040911047) (lf 40133315338247) (lf 40133315338247)) (node (lf 10551960982613777367054) (lf 140204578824383) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279136281) (lf 3309943) (lf 66524279136281) (lf 66524279136281)) (lf 8781650092566125265038)) (node (node (lf 24740152582149) (lf 1957999) (lf 24740152582149) (lf 24740152582149)) (node (lf 10847144912192706764806) (lf 3408145) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 139100905971885) (lf 16577667287)) (node (node (lf 7600842271574581174410) (lf 139104933028069) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1417261) (lf 3162419) (lf 1417261) (lf 1417261)) (lf 117111747289221) (lf 14967070875)) (node (node (lf 48932092846103) (lf 1153058410180837560) (lf 48932092846103) (lf 48932092846103)) (node (lf 97318390276241) (lf 3424597) (lf 97318390276241) (lf 97318390276241)) (lf 12175256455500821782538) (lf 140202833862863)))) (node (node (node (node (lf 4630585349) (lf 193520556818520) (lf 4630585349) (lf 4630585349)) (node (lf 10404369013426366930954) (lf 140204578791643) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 7852204085) (lf 3375457) (lf 7852204085) (lf 7852204085)) (lf 1495245658989871116)) (node (node (lf 84122371432581) (lf 62129453998121) (lf 84122371432581) (lf 84122371432581)) (node (lf 15100780697) (lf 17249050873) (lf 15100780697) (lf 15100780697)) (node (lf 4094124075) (lf 3506557) (lf 4094124075) (lf 4094124075)) (lf 8855446076609906966672)) (node (node (lf 95118293049477) (lf 132507192090831) (lf 95118293049477) (lf 95118293049477)) (node (lf 57728185999397) (lf 3326235) (lf 57728185999397) (lf 57728185999397)) (lf 17114325167) (lf 48933972287513)) (node (node (lf 7674638247921714299016) (lf 13798732086666477748278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 6936768500368374268044) (lf 3506491) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 127007486189767) (lf 68725718491165))) (node (node (node (lf 13221798021) (lf 15705358564) (lf 13221798021) (lf 13221798021)) (node (lf 33537051025421) (lf 17249050875) (lf 33537051025421) (lf 33537051025421)) (node (lf 16443154597) (lf 3359079) (lf 16443154597) (lf 16443154597)) (lf 13758931085)) (node (node (lf 1812045835) (lf 16846282987) (lf 1812045835) (lf 1812045835)) (node (lf 55528357404677) (lf 3318163) (lf 55528357404677) (lf 55528357404677)) (node (lf 16845889723) (lf 1671244) (lf 16845889723) (lf 16845889723)) (lf 7852499029)) (node (node (lf 25840603766799) (lf 9372026984762366017710) (lf 25840603766799) (lf 25840603766799)) (node (lf 828759099802173604) (lf 3309861) (lf 828759099802173604) (lf 828759099802173604)) (lf 12685090993) (lf 119311307448473)) (node (node (lf 954862087519273109) (lf 1144050110474928310) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 131403519221931) (lf 3293511) (lf 131403519221931) (lf 131403519221931)) (lf 12101460469257547055112) (lf 8265136760400524181660))) (node (node (node (lf 11208302727) (lf 7449944167) (lf 11208302727) (lf 11208302727)) (node (lf 34636696870935) (lf 69826975227967) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416639143) (lf 3482023) (lf 12416639143) (lf 12416639143)) (lf 122609439695047)) (node (node (lf 13624270987) (lf 16980517037) (lf 13624270987) (lf 13624270987)) (node (lf 1368103) (lf 3490055) (lf 1368103) (lf 1368103)) (lf 12685107373) (lf 9003002018649834291348)) (node (node (lf 96217938927759) (lf 1153054011731607728) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218878664843) (lf 3375405) (lf 96218878664843) (lf 96218878664843)) (lf 55530505150469) (lf 8255168603)) (node (node (lf 118209782145159) (lf 13872496543862660726840) (lf 118209782145159) (lf 118209782145159)) (node (lf 8781505959783715651726) (lf 3539277) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 972891882211803272) (lf 52232909873183))) (node (node (node (lf 13745036271621) (lf 15503777959) (lf 13745036271621) (lf 13745036271621)) (node (lf 10671546511) (lf 9445881521099734106334) (lf 10671546511) (lf 10671546511)) (node (lf 66524279021593) (lf 3449251) (lf 66524279021593) (lf 66524279021593)) (lf 132505178595533)) (node (node (lf 42334217707533) (lf 69826572574823) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338443943) (lf 3522833) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 14967038103)) (node (node (lf 9346855575561) (lf 136905641205941) (lf 9346855575561) (lf 9346855575561)) (node (lf 11068316684945203691532) (lf 3309875) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1026937276964839556) (lf 1810525)) (node (node (lf 10330428896601853558792) (lf 69827377979451) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879653521) (lf 3408215) (lf 11879653521) (lf 11879653521)) (lf 120410416455883) (lf 122610245034143))))) (node (node (node (node (node (lf 90117) (lf 140202699514015) (lf 90117) (lf 90117)) (node (lf 10330573028832560971784) (lf 69827243499579) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 483381) (lf 3211609) (lf 483381) (lf 483381)) (lf 129206509461643)) (node (node (lf 22541666230281) (lf 66527500755017) (lf 22541666230281) (lf 22541666230281)) (node (lf 122606218043535) (lf 9408965512754617893054) (lf 122606218043535) (lf 122606218043535)) (node (lf 101717107875993) (lf 3187075) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353743)) (node (node (lf 81000834017446539126980612) (lf 62129856700463) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005338427527) (lf 3293463) (lf 127005338427527) (lf 127005338427527)) (lf 69823216672815) (lf 1777753)) (node (node (lf 149534722342920) (lf 1135041811574325428) (lf 149534722342920) (lf 149534722342920)) (node (lf 1351112876580175884) (lf 3522869) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 56630687899719) (lf 51133398229021))) (node (node (node (lf 4630814725) (lf 15101305049) (lf 4630814725) (lf 4630814725)) (node (lf 120409073901723) (lf 1135045110511911098) (lf 120409073901723) (lf 120409073901723)) (node (lf 7852171301) (lf 3514795) (lf 7852171301) (lf 7852171301)) (lf 13758980293)) (node (node (lf 110512261111941) (lf 8255299691) (lf 110512261111941) (lf 110512261111941)) (node (lf 1843345) (lf 17248952545) (lf 1843345) (lf 1843345)) (node (lf 8254906427) (lf 3473791) (lf 8254906427) (lf 8254906427)) (lf 745559)) (node (node (lf 7526974222789667537028) (lf 140203907735759) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920940888539839889416) (lf 3490077) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 105015642808479) (lf 66526426767385)) (node (node (lf 29138736029701) (lf 140204444672183) (lf 29138736029701) (lf 29138736029701)) (node (lf 61026049810447) (lf 3326271) (lf 61026049810447) (lf 61026049810447)) (lf 127008023109831) (lf 121510733389981))) (node (node (node (lf 2617319431) (lf 7852564549) (lf 2617319431) (lf 2617319431)) (node (lf 51131384569877) (lf 17249050813) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825655847) (lf 3211625) (lf 3825655847) (lf 3825655847)) (lf 52232104534031)) (node (node (lf 5033287691) (lf 15772246187) (lf 5033287691) (lf 5033287691)) (node (lf 99517413531813) (lf 3424517) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 2064508) (lf 1548349) (lf 1548349)) (lf 102762974726248130400518164)) (node (node (lf 25840603750407) (lf 202317723713640) (lf 25840603750407) (lf 25840603750407)) (node (lf 1400875) (lf 3375401) (lf 1400875) (lf 1400875)) (lf 2105529) (lf 136903761928345)) (node (node (lf 30238650343447) (lf 66528440295513) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015105904807) (lf 3457353) (lf 105015105904807) (lf 105015105904807)) (lf 110514274869385) (lf 1826911))) (node (node (node (lf 11208417415) (lf 7449927751) (lf 11208417415) (lf 11208417415)) (node (lf 34636696838159) (lf 14093884496544902398014) (lf 34636696838159) (lf 34636696838159)) (node (lf 12282290327) (lf 3228021) (lf 12282290327) (lf 12282290327)) (lf 131406606491847)) (node (node (lf 15944059559947) (lf 16980222125) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628540153895) (lf 3457291) (lf 56628540153895) (lf 56628540153895)) (lf 12685058221) (lf 6376054855)) (node (node (lf 113811198697611) (lf 66528306045013) (lf 113811198697611) (lf 113811198697611)) (node (lf 129205167055019) (lf 3522861) (lf 129205167055019) (lf 129205167055019)) (lf 11953940565911115702276) (lf 104576584825608357357895706)) (node (node (lf 963870386419851398) (lf 136905775325369) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97318524526737) (lf 3162451) (lf 97318524526737) (lf 97318524526737)) (lf 58829979623499) (lf 69825364353055)))) (node (node (node (node (lf 1138821) (lf 9371954918370892693662) (lf 1138821) (lf 1138821)) (node (lf 14563877001) (lf 13946306040904549089338) (lf 14563877001) (lf 14563877001)) (node (lf 1532085) (lf 3473755) (lf 1532085) (lf 1532085)) (lf 1679437)) (node (node (lf 79791760605869319544422404) (lf 62129454227529) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15100797085) (lf 141304358969585) (lf 15100797085) (lf 15100797085)) (node (lf 16711622837) (lf 3309947) (lf 16711622837) (lf 16711622837)) (lf 114912724066449)) (node (node (lf 95118293049483) (lf 69826438291535) (lf 95118293049483) (lf 95118293049483)) (node (lf 1384489) (lf 3473689) (lf 1384489) (lf 1384489)) (lf 12819325103) (lf 66526426882121)) (node (node (lf 11879456911) (lf 69827109511223) (lf 11879456911) (lf 11879456911)) (node (lf 11611234469) (lf 3506487) (lf 11611234469) (lf 11611234469)) (lf 56630151012359) (lf 53332555767837))) (node (node (node (lf 11074084997) (lf 843877) (lf 11074084997) (lf 11074084997)) (node (lf 981886983952629915) (lf 68727731888189) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622757) (lf 3228003) (lf 12416622757) (lf 12416622757)) (lf 13758980237)) (node (node (lf 110512261243017) (lf 8255266859) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741763391493) (lf 3195139) (lf 24741763391493) (lf 24741763391493)) (node (lf 94905178124558541550600218) (lf 1245208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1794263)) (node (node (lf 1171471) (lf 140203773485231) (lf 1171471) (lf 1171471)) (node (lf 97318121824421) (lf 3440927) (lf 97318121824421) (lf 97318121824421)) (lf 9371806279240076607646) (lf 136904298930391)) (node (node (lf 46732801187861) (lf 140204310323415) (lf 46732801187861) (lf 46732801187861)) (node (lf 11142112669538808283150) (lf 3227973) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1035945575462789254) (lf 139103322218701))) (node (node (node (lf 4764852231) (lf 2007269) (lf 4764852231) (lf 4764852231)) (node (lf 10478164998020038606868) (lf 9445872513900345000124) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309015) (lf 3244399) (lf 4228309015) (lf 4228309015)) (lf 12322848423038629232654)) (node (node (lf 80396297311661228071944203) (lf 16980467917) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 125906229469349) (lf 3490053) (lf 125906229469349) (lf 125906229469349)) (lf 33538661785629) (lf 14564368533)) (node (node (lf 81605370723245044522893318) (lf 24696987752) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 58826892337163) (lf 3506473) (lf 58826892337163) (lf 58826892337163)) (lf 46734412161093) (lf 9150593986187708924056)) (node (node (lf 47832447000599) (lf 66528306077753) (lf 47832447000599) (lf 47832447000599)) (node (lf 131403384971407) (lf 3260747) (lf 131403384971407) (lf 131403384971407)) (lf 119310502109321) (lf 53332690001999))) (node (node (node (lf 1122313) (lf 6912794663) (lf 1122313) (lf 1122313)) (node (lf 10551960965571011592206) (lf 140204578889967) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1515577) (lf 3211639) (lf 1515577) (lf 1515577)) (lf 8191291231262545068174)) (node (node (lf 42333143932939) (lf 1135039063197843628) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628540137479) (lf 3211535) (lf 56628540137479) (lf 56628540137479)) (lf 16980091053) (lf 103367511432038939215052822)) (node (node (lf 113811198828687) (lf 13724936103172250566740) (lf 113811198828687) (lf 113811198828687)) (node (lf 1053937981860438154) (lf 3457327) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 117111478853765) (lf 14832853147)) (node (node (lf 48929945346069) (lf 9445854497302812229816) (lf 48929945346069) (lf 48929945346069)) (node (lf 11879702673) (lf 3293523) (lf 11879702673) (lf 11879702673)) (lf 50033081278475) (lf 140202833862875)))) (node (node (node (node (lf 872488965) (lf 1585320401457348696) (lf 872488965) (lf 872488965)) (node (lf 32437673631771) (lf 139105067163867) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094107701) (lf 3244383) (lf 4094107701) (lf 4094107701)) (lf 1495245658989871172)) (node (node (lf 92919001325703) (lf 57731139051561) (lf 92919001325703) (lf 92919001325703)) (node (lf 1843359) (lf 17249067233) (lf 1843359) (lf 1843359)) (node (lf 16711622809) (lf 3416479) (lf 16711622809) (lf 16711622809)) (lf 132505178546321)) (node (node (lf 112709673787525) (lf 110620845065368920025317422) (lf 112709673787525) (lf 112709673787525)) (node (lf 57728185999399) (lf 3244315) (lf 57728185999399) (lf 57728185999399)) (lf 12819292319) (lf 66526963769429)) (node (node (lf 11879456905) (lf 69826975031351) (lf 11879456905) (lf 11879456905)) (node (lf 12685025453) (lf 3359035) (lf 12685025453) (lf 12685025453)) (lf 12027736550504451858438) (lf 68725718556749))) (node (node (node (lf 13221601413) (lf 1892581) (lf 13221601413) (lf 13221601413)) (node (lf 15944730714125) (lf 1711436586065559612) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058197) (lf 3391845) (lf 12685058197) (lf 12685058197)) (lf 14832771277)) (node (node (lf 7379454317793767399556) (lf 2056427) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528088969221) (lf 3260675) (lf 55528088969221) (lf 55528088969221)) (node (lf 16845873339) (lf 1409068) (lf 16845873339) (lf 16845873339)) (lf 5973385285)) (node (node (lf 17043571204103) (lf 131407143362735) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318121824393) (lf 3178789) (lf 97318121824393) (lf 97318121824393)) (lf 17248542905) (lf 123709622493385)) (node (node (lf 117110136348821) (lf 1144050661371723990) (lf 117110136348821) (lf 117110136348821)) (node (lf 11142328850567594819598) (lf 3211591) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 57729259986953) (lf 121510330736797))) (node (node (node (lf 79187223900077411688054791) (lf 16443547813) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8117414155484147122316) (lf 69827243663423) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7986405399) (lf 3408241) (lf 7986405399) (lf 7986405399)) (lf 114912858267791)) (node (node (lf 13624254603) (lf 16175112397) (lf 13624254603) (lf 13624254603)) (node (lf 1026915284316102788) (lf 3383707) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 11658617006051033448476) (lf 16443416773)) (node (node (lf 87420906365063) (lf 17248952529) (lf 87420906365063) (lf 87420906365063)) (node (lf 10994736881380184383498) (lf 3260715) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 46734143692805) (lf 8255152219)) (node (node (lf 10256777044238889312262) (lf 13872496543863466164280) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7010555477762724118670) (lf 3391821) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 936859236700815496) (lf 53332689936415))) (node (node (node (lf 22541666164743) (lf 16040911015) (lf 22541666164743) (lf 22541666164743)) (node (lf 10671579287) (lf 140204310388959) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 3342711) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092016033906830)) (node (node (lf 42332338626565) (lf 69826572574827) (lf 42332338626565) (lf 42332338626565)) (node (lf 10847144912193109417990) (lf 3440913) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 139100905971869) (lf 14564384919)) (node (node (lf 7600842271574581174406) (lf 139104933028053) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538124898341) (lf 3195187) (lf 33538124898341) (lf 33538124898341)) (lf 125907840311429) (lf 16846119115)) (node (node (lf 31337759285257) (lf 2056315) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030833321) (lf 3473749) (lf 132503030833321) (lf 132503030833321)) (lf 12175328513094859710474) (lf 123710025097375)))) (node (node (node (node (lf 1409392645) (lf 193520556802136) (lf 1409392645) (lf 1409392645)) (node (lf 10404369013426501148682) (lf 140204578791611) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074917) (lf 3408225) (lf 4094074917) (lf 4094074917)) (lf 12249052438445024641036)) (node (node (lf 92918464454789) (lf 66527500509225) (lf 92918464454789) (lf 92918464454789)) (node (lf 1286289) (lf 17249050865) (lf 1286289) (lf 1286289)) (node (lf 4094124059) (lf 3539325) (lf 4094124059) (lf 4094124059)) (lf 8855446076609906933904)) (node (node (lf 112710479093893) (lf 132507192090799) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112224777) (lf 3375389) (lf 57727112224777) (lf 57727112224777)) (lf 17114325151) (lf 66526426865689)) (node (node (lf 1220629) (lf 13798705064517816729654) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 3178813) (lf 1433647) (lf 1433647)) (lf 113812943986823) (lf 105181121517887267174711324))) (node (node (node (lf 7231862348606289805445) (lf 1876069) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 51129237069837) (lf 16980599029) (lf 51129237069837) (lf 51129237069837)) (node (lf 16443154581) (lf 3424615) (lf 16443154581) (lf 16443154581)) (lf 8117504253868195217548)) (node (node (lf 2885787659) (lf 16040943819) (lf 2885787659) (lf 2885787659)) (node (lf 10773132750418941878276) (lf 3326211) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12550758555) (lf 1687630) (lf 12550758555) (lf 12550758555)) (lf 6241820693)) (node (node (lf 43432789811215) (lf 8855513644349823500462) (lf 43432789811215) (lf 43432789811215)) (node (lf 792726454291169416) (lf 3326245) (lf 792726454291169416) (lf 792726454291169416)) (lf 1548473) (lf 136903762026649)) (node (node (lf 954862087250813060) (lf 2039929) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97318524477583) (lf 3342663) (lf 97318524477583) (lf 97318524477583)) (lf 12101532526851584983048) (lf 9298167940976811344028))) (node (node (node (lf 13355786375) (lf 7986815079) (lf 13355786375) (lf 13355786375)) (node (lf 52228882915351) (lf 69826975096895) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416639127) (lf 3506545) (lf 12416639127) (lf 12416639127)) (lf 131405532717255)) (node (node (lf 11476885643) (lf 16174915757) (lf 11476885643) (lf 11476885643)) (node (lf 30239724216359) (lf 3522823) (lf 30239724216359) (lf 30239724216359)) (lf 12685107357) (lf 1761367)) (node (node (lf 113810124972175) (lf 2007157) (lf 113810124972175) (lf 113810124972175)) (node (lf 129204361732267) (lf 3391789) (lf 129204361732267) (lf 129204361732267)) (lf 11953940565911115726917) (lf 6376087579)) (node (node (lf 819742003801809030) (lf 13872496542763149099064) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8781505959783715618958) (lf 3359055) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1663051) (lf 69825364451359))) (node (node (node (lf 22541129293829) (lf 1108016365720617126) (lf 22541129293829) (lf 22541129293829)) (node (lf 14966579351) (lf 9445881521099734106302) (lf 14966579351) (lf 14966579351)) (node (lf 11511308765289750364200) (lf 3473785) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 114912858316945)) (node (node (lf 24740957888517) (lf 62129856897103) (lf 24740957888517) (lf 24740957888517)) (node (lf 100616656707719) (lf 3178773) (lf 100616656707719) (lf 100616656707719)) (lf 34638576082975) (lf 16577650887)) (node (node (lf 1224988445433233416) (lf 136905641074869) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1351112876580225060) (lf 3326259) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1630279) (lf 53332555817037)) (node (node (lf 10330573011789929414664) (lf 68727732002907) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16174686377) (lf 3424599) (lf 16174686377) (lf 16174686377)) (lf 129206509478091) (lf 140202699612319))))) (node (node (node (node (node (lf 90119) (lf 8265145767599913156766) (lf 90119) (lf 90119)) (node (lf 14563877015) (lf 67627146502203) (lf 14563877015) (lf 14563877015)) (node (lf 483383) (lf 3293529) (lf 483383) (lf 483383)) (lf 1053955576194228362)) (node (node (lf 40133852274697) (lf 66527500754985) (lf 40133852274697) (lf 40133852274697)) (node (lf 8191210140077751713934) (lf 141304359002361) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 136901614297257) (lf 3219847) (lf 136901614297257) (lf 136901614297257)) (lf 132505178595473)) (node (node (lf 81000834017453136196747268) (lf 69826438324303) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 819750800968704134) (lf 3375385) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672799) (lf 53332287348809)) (node (node (lf 149534722326536) (lf 2023543) (lf 149534722326536) (lf 149534722326536)) (node (lf 11879686315) (lf 3408183) (lf 11879686315) (lf 11879686315)) (lf 56629748359175) (lf 68725718605853))) (node (node (node (lf 78582687194285503361908741) (lf 15101305041) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 120409073868939) (lf 1144052309766652090) (lf 120409073868939) (lf 120409073868939)) (node (lf 7852171285) (lf 3539297) (lf 7852171285) (lf 7852171285)) (lf 112713566560397)) (node (node (lf 92919001391241) (lf 7449960523) (lf 92919001391241) (lf 92919001391241)) (node (lf 1008893188419813520) (lf 9482770506747171700960) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 3959775259) (lf 3506559) (lf 3959775259) (lf 3959775259)) (lf 185823505596500)) (node (node (lf 7527046280383705464964) (lf 140203907735727) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 89464347826474012186542088) (lf 3522845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833775) (lf 103972048137830297584173128)) (node (node (lf 46730922074117) (lf 136905775440087) (lf 46730922074117) (lf 46730922074117)) (node (lf 61027123585063) (lf 3350935) (lf 61027123585063) (lf 61027123585063)) (lf 118211393151111) (lf 139103053766813))) (node (node (node (lf 4764803079) (lf 7852564517) (lf 4764803079) (lf 4764803079)) (node (lf 51131384569869) (lf 16980549853) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825655831) (lf 3391851) (lf 3825655831) (lf 3825655831)) (lf 61028197556239)) (node (node (lf 2885902347) (lf 16980517099) (lf 2885902347) (lf 2885902347)) (node (lf 95119098552453) (lf 3449251) (lf 95119098552453) (lf 95119098552453)) (node (lf 33539064438813) (lf 2080894) (lf 33539064438813) (lf 33539064438813)) (lf 14832836821)) (node (node (lf 43432789794823) (lf 202317723713640) (lf 43432789794823) (lf 43432789794823)) (node (lf 32438747504683) (lf 3408169) (lf 32438747504683) (lf 32438747504683)) (lf 2105521) (lf 8265118743802991411352)) (node (node (lf 47830836387863) (lf 66528440295481) (lf 47830836387863) (lf 47830836387863)) (node (lf 96218744414351) (lf 3539273) (lf 96218744414351) (lf 96218744414351)) (lf 119311039013063) (lf 53332690034767))) (node (node (node (lf 13355901063) (lf 7449927719) (lf 13355901063) (lf 13355901063)) (node (lf 52228882882575) (lf 14093884496544365527102) (lf 52228882882575) (lf 52228882882575)) (node (lf 16577388711) (lf 3277173) (lf 16577388711) (lf 16577388711)) (lf 122609439662223)) (node (node (lf 24740152582155) (lf 1135039063198040268) (lf 24740152582155) (lf 24740152582155)) (node (lf 56627600613383) (lf 3522827) (lf 56627600613383) (lf 56627600613383)) (lf 12685058205) (lf 6376054807)) (node (node (lf 96217938911367) (lf 68727329300565) (lf 96217938911367) (lf 96217938911367)) (node (lf 129204361715851) (lf 3359023) (lf 129204361715851) (lf 129204361715851)) (lf 117111747322053) (lf 14967087323)) (node (node (lf 1253401) (lf 136905641107641) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 3195219) (lf 11879702697) (lf 11879702697)) (lf 50032947060747) (lf 105785658228184424664186958)))) (node (node (node (node (lf 1138823) (lf 1843297) (lf 1138823) (lf 1138823)) (node (lf 7969822186296669536392) (lf 140204713140459) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1532087) (lf 3490139) (lf 1532087) (lf 1532087)) (lf 51132458688581)) (node (node (lf 84122371432583) (lf 62129454227497) (lf 84122371432583) (lf 84122371432583)) (node (lf 1302681) (lf 141304358969569) (lf 1302681) (lf 1302681)) (node (lf 136901614280873) (lf 3342715) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741)) (node (node (lf 112710479093899) (lf 69826438291503) (lf 112710479093899) (lf 112710479093899)) (node (lf 31338833174565) (lf 3490073) (lf 31338833174565) (lf 31338833174565)) (lf 12819325087) (lf 48934106505241)) (node (node (lf 14026940559) (lf 66528440148023) (lf 14026940559) (lf 14026940559)) (node (lf 12684992683) (lf 3522871) (lf 12684992683) (lf 12684992683)) (lf 56630687883271) (lf 68725987057741))) (node (node (node (lf 13221568645) (lf 876645) (lf 13221568645) (lf 13221568645)) (node (lf 981886983818403978) (lf 1711436586065756252) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12416622741) (lf 3260771) (lf 12416622741) (lf 12416622741)) (lf 121510062301381)) (node (node (lf 6198790635083801870468) (lf 7181262891) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819341499) (lf 1277980) (lf 12819341499) (lf 12819341499)) (lf 14631485652)) (node (node (lf 17043571204107) (lf 131407411798191) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716168335525) (lf 3473695) (lf 101716168335525) (lf 101716168335525)) (lf 1564861) (lf 136903762043081)) (node (node (lf 10182981059645284720644) (lf 140204310323383) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11142328850567594852390) (lf 3260741) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1035945575865442438) (lf 123709890863261))) (node (node (node (lf 2617434119) (lf 1876165) (lf 2617434119) (lf 2617434119)) (node (lf 10478164998020038606860) (lf 2089087) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7986470967) (lf 3285391) (lf 7986470967) (lf 7986470967)) (lf 12322920480632667160590)) (node (node (lf 9597722763) (lf 16980467885) (lf 9597722763) (lf 9597722763)) (node (lf 125905424130181) (lf 3514795) (lf 125905424130181) (lf 125905424130181)) (lf 68723570810925) (lf 14832804037)) (node (node (lf 87420906365067) (lf 17248952559) (lf 87420906365067) (lf 87420906365067)) (node (lf 32438747488267) (lf 3522857) (lf 32438747488267) (lf 32438747488267)) (lf 55530505183301) (lf 1794139)) (node (node (lf 30238650327047) (lf 66528305946681) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015105872015) (lf 3293515) (lf 105015105872015) (lf 105015105872015)) (lf 119311039013001) (lf 69825498701911))) (node (node (node (lf 13745036271623) (lf 108203214782563847118569510) (lf 13745036271623) (lf 13745036271623)) (node (lf 10551960982613777399830) (lf 140204578889951) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339772715033) (lf 3252619) (lf 31339772715033) (lf 31339772715033)) (lf 8781587041621250719886)) (node (node (lf 42334217674763) (lf 1135035764260307116) (lf 42334217674763) (lf 42334217674763)) (node (lf 10846928735012546469894) (lf 3244303) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 16980091037) (lf 14967054551)) (node (node (lf 6420178585566483398790) (lf 13724918087123332661300) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1053944578930204810) (lf 3506479) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125907571875973) (lf 14967070923)) (node (node (lf 31337759301641) (lf 1121531563521802424) (lf 31337759301641) (lf 31337759301641)) (node (lf 16174686383) (lf 3342675) (lf 16174686383) (lf 16174686383)) (lf 58829174300683) (lf 123710025162959)))) (node (node (node (node (lf 1409359877) (lf 1585320401457348696) (lf 1409359877) (lf 1409359877)) (node (lf 50029859676187) (lf 139105067163835) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825639461) (lf 3293535) (lf 3825639461) (lf 3825639461)) (lf 12249052438445024641036)) (node (node (lf 110511187370119) (lf 66528037642313) (lf 110511187370119) (lf 110511187370119)) (node (lf 10537345169) (lf 141304224751857) (lf 10537345169) (lf 10537345169)) (node (lf 136901614182553) (lf 3441021) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353681)) (node (node (lf 95118293082253) (lf 110621361574202983892762670) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 3277083) (lf 57727112241161) (lf 57727112241161)) (lf 17114325175) (lf 53332287332377)) (node (node (lf 14026940553) (lf 65427854778423) (lf 14026940553) (lf 14026940553)) (node (lf 12684992677) (lf 3391803) (lf 12684992677) (lf 12684992677)) (lf 12027736550504854511622) (lf 51132995575837))) (node (node (node (lf 11074183301) (lf 1925349) (lf 11074183301) (lf 11074183301)) (node (lf 33537051025429) (lf 14020088513050675216444) (lf 33537051025429) (lf 33537051025429)) (node (lf 16443220149) (lf 3424613) (lf 16443220149) (lf 16443220149)) (lf 14832738501)) (node (node (lf 1138699) (lf 1925323) (lf 1138699) (lf 1138699)) (node (lf 29140078338053) (lf 3285391) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819325099) (lf 1425454) (lf 12819325099) (lf 12819325099)) (lf 5973385237)) (node (node (lf 25839664226311) (lf 140203773255855) (lf 25839664226311) (lf 25839664226311)) (node (lf 101716168335497) (lf 3227941) (lf 101716168335497) (lf 101716168335497)) (lf 1564849) (lf 136904298930389)) (node (node (lf 810733705035423876) (lf 1144050661371723958) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 91277957943849737030778894) (lf 3227975) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 57730333745221) (lf 139103053717661))) (node (node (node (lf 9597689991) (lf 15369543845) (lf 9597689991) (lf 9597689991)) (node (lf 1302559) (lf 69827243532351) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407757334) (lf 3441009) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 131406606508239)) (node (node (lf 10403045515) (lf 16175112365) (lf 10403045515) (lf 10403045515)) (node (lf 1026919682362613892) (lf 3424519) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 11658900734477227950124) (lf 14295802005)) (node (node (lf 96216999387271) (lf 17248952497) (lf 96216999387271) (lf 96216999387271)) (node (lf 10994736881380318601226) (lf 3309867) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 55531042086981) (lf 6241869851)) (node (node (lf 10256777044239291965446) (lf 13872496543863466033208) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8781505959783715651750) (lf 3457357) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972888033719779464) (lf 69825498701855))) (node (node (node (lf 40133852209159) (lf 16577781959) (lf 40133852209159) (lf 40133852209159)) (node (lf 10671579279) (lf 140204310388927) (lf 10671579279) (lf 10671579279)) (node (lf 66524279119913) (lf 3408249) (lf 66524279119913) (lf 66524279119913)) (lf 114912858317001)) (node (node (lf 24740957921293) (lf 62129856929871) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059377319) (lf 3457297) (lf 100617059377319) (lf 100617059377319)) (lf 139100905906333) (lf 14967038151)) (node (node (lf 7600842271574514024582) (lf 139104933028021) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 24741897609229) (lf 3227955) (lf 24741897609229) (lf 24741897609229)) (lf 1026937276964864197) (lf 14698504347)) (node (node (lf 48929945329673) (lf 69827377979499) (lf 48929945329673) (lf 48929945329673)) (node (lf 11879686289) (lf 3490133) (lf 11879686289) (lf 11879686289)) (lf 12175328519691929477130) (lf 140202833862815)))) (node (node (node (node (lf 4630618117) (lf 15101321437) (lf 4630618117) (lf 4630618117)) (node (lf 120407060603019) (lf 140204578660539) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094074901) (lf 3440993) (lf 4094074901) (lf 4094074901)) (lf 1495245658989821964)) (node (node (lf 110510650499205) (lf 108807456308923179341512744) (lf 110510650499205) (lf 110510650499205)) (node (lf 1843357) (lf 17249050849) (lf 1843357) (lf 1843357)) (node (lf 8254890043) (lf 3359103) (lf 8254890043) (lf 8254890043)) (lf 8855446076609772716176)) (node (node (lf 112711552835717) (lf 140203907735783) (lf 112711552835717) (lf 112711552835717)) (node (lf 57728185999369) (lf 3391773) (lf 57728185999369) (lf 57728185999369)) (lf 105015911243935) (lf 66526963769417)) (node (node (lf 15944596496389) (lf 13798732086115580952630) (lf 15944596496389) (lf 15944596496389)) (node (lf 25841409253391) (lf 3244349) (lf 25841409253391) (lf 25841409253391)) (lf 127008023060679) (lf 123709890977997))) (node (node (node (lf 1105927) (lf 7852597349) (lf 1105927) (lf 1105927)) (node (lf 51131384569883) (lf 139105067245757) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002857885867424645268) (lf 3457383) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1695823)) (node (node (lf 5033271307) (lf 16040943787) (lf 5033271307) (lf 5033271307)) (node (lf 10773348923201055662084) (lf 3350935) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16845856939) (lf 1835104) (lf 16845856939) (lf 16845856939)) (lf 7852433477)) (node (node (lf 43433863553039) (lf 9372022478413690945710) (lf 43433863553039) (lf 43433863553039)) (node (lf 828755251310133384) (lf 3211559) (lf 828755251310133384) (lf 828755251310133384)) (lf 1548465) (lf 136904298930377)) (node (node (lf 954862087519248516) (lf 66528440393833) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 131403519221927) (lf 3375433) (lf 131403519221927) (lf 131403519221927)) (lf 12101532535098123534344) (lf 9298167940976811278492))) (node (node (node (lf 10134610055) (lf 7047274567) (lf 10134610055) (lf 10134610055)) (node (lf 34636696870927) (lf 69826438225983) (lf 34636696870927) (lf 34636696870927)) (node (lf 16577405111) (lf 3539313) (lf 16577405111) (lf 16577405111)) (lf 113813078204559)) (node (node (lf 13624500363) (lf 16980418765) (lf 13624500363) (lf 13624500363)) (node (lf 25841275035655) (lf 3178761) (lf 25841275035655) (lf 25841275035655)) (lf 16980091067) (lf 5973401671)) (node (node (lf 113811198713999) (lf 68727597867109) (lf 113811198713999) (lf 113811198713999)) (node (lf 102815948431499) (lf 3440941) (lf 102815948431499) (lf 102815948431499)) (lf 11953868503918762827780) (lf 8255135819)) (node (node (lf 963857191877664902) (lf 141303956300021) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8781505959233624260750) (lf 3408207) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 50033081294923) (lf 69825364418639))) (node (node (node (lf 40133315338245) (lf 66528037642343) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819095695) (lf 9445881521099733975230) (lf 12819095695) (lf 12819095695)) (node (lf 12416639145) (lf 3506553) (lf 12416639145) (lf 12416639145)) (lf 123709085573321)) (node (node (lf 42333143932933) (lf 62129856897071) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875314855) (lf 3277077) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705583) (lf 14430036119)) (node (node (lf 1224988445433233416) (lf 139104664461493) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1351104630041640972) (lf 3391797) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 47834058006599) (lf 68725987057755)) (node (node (lf 10330573028832560988180) (lf 68727731871803) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16174686353) (lf 3473751) (lf 16174686353) (lf 16174686353)) (lf 113813212455051) (lf 140202699579599))))) (node (node (node (node (node (lf 141837671120900) (lf 9371954918371161194654) (lf 141837671120900) (lf 141837671120900)) (node (lf 10268876937) (lf 13946306041455445884986) (lf 10268876937) (lf 10268876937)) (node (lf 168229171806260) (lf 3359067) (lf 168229171806260) (lf 168229171806260)) (lf 1053962173263995018)) (node (node (lf 40134926016521) (lf 57731273269289) (lf 40134926016521) (lf 40134926016521)) (node (lf 10671595673) (lf 141304359002337) (lf 10671595673) (lf 10671595673)) (node (lf 12416622761) (lf 3244411) (lf 12416622761) (lf 12416622761)) (lf 123709085556937)) (node (node (lf 95117487743115) (lf 69826438324271) (lf 95117487743115) (lf 95117487743115)) (node (lf 1035927981128999046) (lf 3408153) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823216607263) (lf 66526963769431)) (node (node (lf 9731956877) (lf 69827109511271) (lf 9731956877) (lf 9731956877)) (node (lf 103915460059301) (lf 3424567) (lf 103915460059301) (lf 103915460059301)) (lf 56630687948871) (lf 53332555767885))) (node (node (node (lf 9463472261) (lf 15101272273) (lf 9463472261) (lf 9463472261)) (node (lf 837756402579759242) (lf 2072701) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 93091568025198314593222676) (lf 3162467) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14832738507)) (node (node (lf 110511187435657) (lf 7449960491) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351717) (lf 3162371) (lf 1351717) (lf 1351717)) (node (lf 8254873643) (lf 3539327) (lf 8254873643) (lf 8254873643)) (lf 1761493)) (node (node (lf 7527046286980976582794) (lf 132507191861423) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920940896786378440712) (lf 3359007) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 140200551833759) (lf 103972048106303450790821912)) (node (node (lf 46732801155093) (lf 136905775440055) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026049777679) (lf 3547567) (lf 61026049777679) (lf 61026049777679)) (lf 127007486173319) (lf 123709890928845))) (node (node (node (lf 1543626759) (lf 6778560549) (lf 1543626759) (lf 1543626759)) (node (lf 10478020865789331144716) (lf 16980549821) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7986421815) (lf 3457387) (lf 7986421815) (lf 7986421815)) (lf 61029271330887)) (node (node (lf 5033385995) (lf 16175161549) (lf 5033385995) (lf 5033385995)) (node (lf 125905692598437) (lf 3457285) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 14564368581)) (node (node (lf 43433863667727) (lf 24696987758) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841543503883) (lf 3424553) (lf 25841543503883) (lf 25841543503883)) (lf 1153025970829459632) (lf 9150593986187843240088)) (node (node (lf 30238247673863) (lf 66528440164409) (lf 30238247673863) (lf 30238247673863)) (node (lf 131403384971431) (lf 3162443) (lf 131403384971431) (lf 131403384971431)) (lf 114912455614601) (lf 69825498701915))) (node (node (node (lf 13356032135) (lf 7986798663) (lf 13356032135) (lf 13356032135)) (node (lf 52231030431767) (lf 14093884494345342271550) (lf 52231030431767) (lf 52231030431767)) (node (lf 16577388695) (lf 3309941) (lf 16577388695) (lf 16577388695)) (lf 131405532684431)) (node (node (lf 42332338626571) (lf 1135039063198040236) (lf 42332338626571) (lf 42332338626571)) (node (lf 30239724199943) (lf 3178765) (lf 30239724199943) (lf 30239724199943)) (lf 16980091061) (lf 5839052823)) (node (node (lf 113810124955783) (lf 68727329300533) (lf 113810124955783) (lf 113810124955783)) (node (lf 837765199746654346) (lf 3408175) (lf 837765199746654346) (lf 837765199746654346)) (lf 125907840344261) (lf 14832853195)) (node (node (lf 13745439023113) (lf 1153058410315284696) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524493969) (lf 3227987) (lf 97318524493969) (lf 97318524493969)) (lf 58829040082955) (lf 105785658223678075989245982)))) (node (node (node (node (lf 9262121092) (lf 53332690051161) (lf 9262121092) (lf 9262121092)) (node (lf 1269787) (lf 140204713140443) (lf 1269787) (lf 1269787)) (node (lf 12483739828) (lf 3244381) (lf 12483739828) (lf 12483739828)) (lf 42336231399437)) (node (node (lf 92918464454791) (lf 66527500738633) (lf 92918464454791) (lf 92918464454791)) (node (lf 15100797081) (lf 17249067257) (lf 15100797081) (lf 15100797081)) (node (lf 12416524441) (lf 3375485) (lf 12416524441) (lf 12416524441)) (lf 132505178579089)) (node (node (lf 112711552835723) (lf 61029808201775) (lf 112711552835723) (lf 112711552835723)) (node (lf 22542605918217) (lf 3522841) (lf 22542605918217) (lf 22542605918217)) (lf 17114325179) (lf 66526426882073)) (node (node (lf 9731940489) (lf 69826975162455) (lf 9731940489) (lf 9731940489)) (node (lf 11611234445) (lf 3178809) (lf 11611234445) (lf 11611234445)) (lf 12027736550504854519879) (lf 53332555702301))) (node (node (node (lf 10000375941) (lf 876647) (lf 10000375941) (lf 10000375941)) (node (lf 981886983952621706) (lf 1711436586065756220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16443187381) (lf 3309923) (lf 16443187381) (lf 16443187381)) (lf 14027432133)) (node (node (lf 7379382255801213173892) (lf 13355992209000575352874) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 29139809902597) (lf 3227907) (lf 29139809902597) (lf 29139809902597)) (node (lf 12685107371) (lf 1294366) (lf 12685107371) (lf 12685107371)) (lf 1744981)) (node (node (lf 25839664226315) (lf 140203773452495) (lf 25839664226315) (lf 25839664226315)) (node (lf 92919941079177) (lf 3490079) (lf 92919941079177) (lf 92919941079177)) (lf 12819308721) (lf 119311441666201)) (node (node (lf 10182981059645553156100) (lf 140204310192311) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11142328842320922066958) (lf 3293509) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1646665) (lf 139103322218653))) (node (node (node (lf 4764917767) (lf 1876133) (lf 4764917767) (lf 4764917767)) (node (lf 10478164998020038557708) (lf 69827243729007) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 3691307031) (lf 3342703) (lf 3691307031) (lf 3691307031)) (lf 12322920488879339945998)) (node (node (lf 10403029131) (lf 15772262573) (lf 10403029131) (lf 10403029131)) (node (lf 125906229502117) (lf 3547567) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 16443482325)) (node (node (lf 96216999387275) (lf 16175194321) (lf 96216999387275) (lf 96216999387275)) (node (lf 58827831894059) (lf 3162411) (lf 58827831894059) (lf 58827831894059)) (lf 42336097181701) (lf 6376104027)) (node (node (lf 47830836371463) (lf 66527500640313) (lf 47830836371463) (lf 47830836371463)) (node (lf 131404458746023) (lf 3342667) (lf 131404458746023) (lf 131404458746023)) (lf 972891882211819716) (lf 53332690001951))) (node (node (node (lf 22541129293831) (lf 16577847527) (lf 22541129293831) (lf 22541129293831)) (node (lf 10551960982613777399822) (lf 140204578889919) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524279136297) (lf 3277175) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297806)) (node (node (lf 15944059559941) (lf 1135039062795190444) (lf 15944059559941) (lf 15944059559941)) (node (lf 10847144912193109426215) (lf 3375377) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 103915996946589) (lf 14564384967)) (node (node (lf 7600770206283894702214) (lf 13724936101521842143284) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1053944579064422538) (lf 3522863) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125908377247941) (lf 16846151899)) (node (node (lf 48929945346057) (lf 1153058410315055288) (lf 48929945346057) (lf 48929945346057)) (node (lf 11879686313) (lf 3391829) (lf 11879686313) (lf 11879686313)) (lf 12175328519692063703115) (lf 140202833862871)))) (node (node (node (node (lf 2483101701) (lf 193520556818524) (lf 2483101701) (lf 2483101701)) (node (lf 50031738740763) (lf 139105067032763) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639445) (lf 3318163) (lf 3825639445) (lf 3825639445)) (lf 1495237412451287052)) (node (node (lf 110512261111943) (lf 66528037642281) (lf 110512261111943) (lf 110512261111943)) (node (lf 1286297) (lf 141304224751841) (lf 1286297) (lf 1286297)) (node (lf 1531963) (lf 3473789) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360)) (node (node (lf 112711552868493) (lf 140203907735787) (lf 112711552868493) (lf 112711552868493)) (node (lf 31338833158153) (lf 3293467) (lf 31338833158153) (lf 31338833158153)) (lf 12819226783) (lf 66526426865737)) (node (node (lf 14027202705) (lf 13798732086666477748310) (lf 14027202705) (lf 14027202705)) (node (lf 11611185293) (lf 3473723) (lf 11611185293) (lf 11611185293)) (lf 118211393167559) (lf 68725718556701))) (node (node (node (lf 13221666949) (lf 1925351) (lf 13221666949) (lf 13221666949)) (node (lf 51129237069845) (lf 1711436585662906428) (lf 51129237069845) (lf 51129237069845)) (node (lf 12148056213) (lf 3506533) (lf 12148056213) (lf 12148056213)) (lf 121509793800333)) (node (node (lf 1006739467) (lf 1925291) (lf 1006739467) (lf 1006739467)) (node (lf 55528894341157) (lf 3293443) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325083) (lf 1638472) (lf 12819325083) (lf 12819325083)) (lf 6241820741)) (node (node (lf 43431850270727) (lf 9372026984762366017742) (lf 43431850270727) (lf 43431850270727)) (node (lf 6789194545579406164104) (lf 3260709) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 2105535) (lf 136903762026697)) (node (node (lf 954848893111279748) (lf 1117028512710705334) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 97318524510351) (lf 3260743) (lf 97318524510351) (lf 97318524510351)) (lf 12101532535098123534404) (lf 139103053652125))) (node (node (node (lf 10134560903) (lf 1892455) (lf 10134560903) (lf 10134560903)) (node (lf 17044242358287) (lf 69826975227999) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819308727) (lf 3457393) (lf 12819308727) (lf 12819308727)) (lf 122609573945487)) (node (node (lf 11476787339) (lf 16980517069) (lf 11476787339) (lf 11476787339)) (node (lf 1026919682631049348) (lf 3457287) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 11658900734477227950108) (lf 16443416725)) (node (node (lf 113809185431687) (lf 16174948529) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816082665643) (lf 3326251) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128261) (lf 6376087627)) (node (node (lf 100615985504407) (lf 113643491687329514818043960) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781442908838841073806) (lf 3490125) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 972891882211819656) (lf 69825364451407))) (node (node (node (lf 40134925950983) (lf 16577781927) (lf 40134925950983) (lf 40134925950983)) (node (lf 14966579355) (lf 140204310257855) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119897) (lf 3424633) (lf 66524279119897) (lf 66524279119897)) (lf 123709085573325)) (node (node (lf 42333143965709) (lf 62129856929839) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218610196615) (lf 3490065) (lf 96218610196615) (lf 96218610196615)) (lf 9298010295745849426076) (lf 16577716439)) (node (node (lf 1187857) (lf 136905641205973) (lf 1187857) (lf 1187857)) (node (lf 33538124898317) (lf 3277107) (lf 33538124898317) (lf 33538124898317)) (lf 1026937276696404100) (lf 9224371956933029609626)) (node (node (lf 48932092846101) (lf 69827377979483) (lf 48932092846101) (lf 48932092846101)) (node (lf 16174686381) (lf 3359063) (lf 16174686381) (lf 16174686381)) (lf 12175328519692063694858) (lf 140202699612367)))) (node (node (node (node (lf 2483200005) (lf 15101321433) (lf 2483200005) (lf 2483200005)) (node (lf 120409073885339) (lf 1144052860663447770) (lf 120409073885339) (lf 120409073885339)) (node (lf 7852236853) (lf 3473761) (lf 7852236853) (lf 7852236853)) (lf 14027432139)) (node (node (lf 92919001325701) (lf 108807751456828358694338600) (lf 92919001325701) (lf 92919001325701)) (node (lf 1253521) (lf 17249018097) (lf 1253521) (lf 1253521)) (node (lf 4228341803) (lf 3383707) (lf 4228341803) (lf 4228341803)) (lf 712789)) (node (node (lf 112711552966797) (lf 132507192058063) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920724715757726105608) (lf 3440925) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866543) (lf 53332287234073)) (node (node (lf 29139004497941) (lf 140204444672231) (lf 29139004497941) (lf 29139004497941)) (node (lf 61026049810471) (lf 3211583) (lf 61026049810471) (lf 61026049810471)) (lf 118210990497927) (lf 139103322218715))) (node (node (node (lf 1006706695) (lf 7047258181) (lf 1006706695) (lf 1006706695)) (node (lf 33537050976269) (lf 16980599005) (lf 33537050976269) (lf 33537050976269)) (node (lf 1499191) (lf 3539303) (lf 1499191) (lf 1499191)) (lf 61028197556295)) (node (node (lf 1812062219) (lf 16846250187) (lf 1812062219) (lf 1812062219)) (node (lf 10773348927599102173188) (lf 3391749) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16845856923) (lf 1966192) (lf 16845856923) (lf 16845856923)) (lf 5704818709)) (node (node (lf 25840603750411) (lf 1974385) (lf 25840603750411) (lf 25840603750411)) (node (lf 828759099802173576) (lf 3309863) (lf 828759099802173576) (lf 828759099802173576)) (lf 2105533) (lf 123709622395033)) (node (node (lf 1237015) (lf 66528440393817) (lf 1237015) (lf 1237015)) (node (lf 105015240155279) (lf 3408201) (lf 105015240155279) (lf 105015240155279)) (lf 12101532535098123517960) (lf 9298154428528259072156))) (node (node (node (lf 11208351879) (lf 7047274535) (lf 11208351879) (lf 11208351879)) (node (lf 52228882915343) (lf 14093884496544902529118) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292327) (lf 3178869) (lf 12819292327) (lf 12819292327)) (lf 122609439694991)) (node (node (lf 7453250302387237781643) (lf 16980418733) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 56628003282983) (lf 3358987) (lf 56628003282983) (lf 56628003282983)) (lf 103916399599773) (lf 7986683991)) (node (node (lf 96217938911371) (lf 68727597867093) (lf 96217938911371) (lf 96217938911371)) (node (lf 129205167038635) (lf 3457325) (lf 129205167038635) (lf 129205167038635)) (lf 11953940561512800755716) (lf 6107521051)) (node (node (lf 963870386419859607) (lf 136905775554777) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 97318524526761) (lf 3457359) (lf 97318524526761) (lf 97318524526761)) (lf 58829174317131) (lf 52232641437727))) (node (node (node (lf 22541666164741) (lf 62129454243913) (lf 22541666164741) (lf 22541666164741)) (node (lf 14966579343) (lf 9445881521099197104318) (lf 14966579343) (lf 14966579343)) (node (lf 12416639129) (lf 3539321) (lf 12416639129) (lf 12416639129)) (lf 132505178595529)) (node (node (lf 42334217674757) (lf 69826572574799) (lf 42334217674757) (lf 42334217674757)) (node (lf 127004935774343) (lf 3293461) (lf 127004935774343) (lf 127004935774343)) (lf 69823216705567) (lf 16577650839)) (node (node (lf 1224988445433233416) (lf 139104664330421) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1351112876580225036) (lf 3424565) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 56630151028807) (lf 53332555816989)) (node (node (lf 84628054252196339615170568) (lf 69827243630683) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855234388183685070992) (lf 3490135) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314800843) (lf 122609976598687))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e465987b50f4a1ab43bc8cbd051232bc14b8cab0172006c39081f5042e37942008d1b0f9237e268dc8171832307c5698ac9193a2bd40c18cc115321b6c0998139027609740038cb519762aac5578aad156231ac58982190ec2236465f8d71198a268428c8d1a9bcb006c1198cbd195a0a5c6558289195e085c6078dfb0336038410784ed04a61de405c8aa8842f1c542018217035e37946ee4df5800e08646fa8aae981f330c1198cad051232bc14b8cab1bf632f405c801b1bfa303c24d841d1551246648c891f10712aa67048aa915f606bc35087150432206c5898c1f15622b245578af51c1537f66568289195e0a5c65587890eaa37fc6fe8ddd0d4a001c3e7806d0266374e6e98818981f330c1198cad051232bc14b8cab1bf632f405c801b181d383626d84e5081d376655e8b189baf070c13884410401303e7048aa915f6303c40b881b0f921c546ee81af17ce100c6eb4c0f9c122aa457d8c1b183a307c5608ac5159232445848af5181e376420081af0d4208645898ab1155e382e003806d0266060a704caa717c6001c036813303062bd45648c1f102e206c3e48ddc9bb3303c704842514621d8410c8b1315622abc5f380071bba01b46ec4e09880e06bc5ba86a11baf2ac45898218981f100c6eb479b981e1e6a703cc6d17cd38161c383389c07117c43d4e0197b6327c5de4dfd8eaa1aec5538dfd155d378e6f181ae9bff1d5435d8be317ce37f65548ab115f62c4c6fe48d391a620e26fec219080606ba48bc91d122d37ee119829b995a0a6c6544df99bba08646fbcbe71beb31b45894d1b8ffa346a491c92312b132066418c808d271a4c65b4df391b232ca6f8cb71080d37be6788a369bdb109436081af15f62aa45b88be3080e085c3524dd9830604cc12b800704022a9c559841715522ad457d8b771bb137ae57e8de999f6001a597cacd165d379e3528de595f6320c5f1491b9242246c46a88389bc7101c57d8c8316e13786490891b1071377e6418b10815702ac6584ddd8e121c543524ddb93d21bc44f84dd9880e375e0d784a90d8228c26eac81b1ba7060c6e8cc1f1b9f316457a4dcd8f86205a6e5c07305ba08046e4c3271b8f2c2c5a4cc59169137164f78cc09b871c846e0c8971b7f369c40d4dbd95522f8c3524dbb946628dc2548961080d34566108d15146536e64a38db79b06205a48bc9171071279e4f38cc09b6b27c46604da19b4232fa6d9cc9f16c936c604d800e9b5f2b3c6124dad962636ae6368b749b53205c6d3cd831295369662c8c569b47366460e4da18faa1f4c6628cbb124629fa6cfc4a9146513be65d8923197d137e27784df081d2a2e5458cc09b3b308c6104d9b8ec208626cccc79161122e63f78a7d150222e45114d9798ba0c9c6cacacf1699364e4d489ee9b23323c6c7cc9f193936364fc876104322c4c5588b7517ce101c0d386a49b17315c4a34d899592315c6b74d8798a636166498c90813b027465b4d8398ae360662c8c1e9aff29f46624cf199e232426becc1b102135ee3b286c51af31bb435640998132003a6bbca6314ca21844cd4d75958235ce6488a3688af115c20740a5814a32c26b8ca6514c623e44cd4d6f9132252a6b6c5690bb135ae1cc8cb29a9323c447f8d4907b135a662989469acf25cc4ba89710d5a103c69d87ef134214945404d51949625d46ad851f8a3e35426acca0f1ab11ea63d4879f0d5935963f789a114f9356e4b88d5b1a76268453d4d638fe2358649a8a7e91bf237c6594d5f94f234ec4b889e69abb147c5088a7c9ab725cc4b886ad1a7635663f58a7e9aaf13cc270840e9aab25c44f44d478e56351a6a9ca79150228446a8c525081d353e52589f11422338a6a6c19d034233f26a5c54f0a9633f60038cfd0d4935260ae8cba9a8f1cd43564d4582aa053c0074d43869a04fc1d84d419a5e174c36385789a7f01ac0418085196232dc1f989591192235446d8d2f107221c443985d306761b1c01c85789a7b234446288389a7724ac49888389a7325744ed4d3796422d7e62c8b5e9a6b17642eb85670ad220e42d0800e9a671a1c67085d90bae20a42b286f50d5934c612487950f061a92697c8b10bb2175c4268d2d90e220e2695c519196934a64098d278c3a349660d8d2399262f4a690c15d0331347e156837c9a3b004c07480069a3724d45404d1993b6275443e899c9a2f2c8c68acc231931344e34288130fa632ea688c9f91465235e66188d71971343e65f892512b134361a1837e9a171f4c4094d09985e20c2683c345076134163ce86ac90cb21941784d0399ea2562680c845070533fe0038ab9156d33f65f48cfb989a2aca67cca79198933de3c78791119732e44658cc299eb22c41a0833f109e21cc41c4cf388fa121c2074cf19926306a677c91d12b133b648d8cb499d7306c674cc931639339e1a2837a99cb27c44f78975134e103a671c48d090a103a670c7290e661ab266fc8d3197133763c8881a99b71e3c30c4197832e32a266cc6890cfe32e42f08cba99af218422986e90d4a2f945f48aad156a31ac616899d11e620c266ac6d708762602669c8950e3a2742668c2fd0586103a17cccb105f232d2667c6750ad219a42fe800e999b1f143e586a4867b0cf46584ccb81b21822664c6690ce203643034cc793b62744223899c8b6f16fc2db80450b29) (q (ReplayFast.packedGroup 6 0x3bc65678af887e70fcc4ac4eef8146025c00743d787ae32d245dc66b0ce222ec3034eed92b2235448c43dd87ba32d2775c27104de07046fa4ee98386070467d4ee792ba28da482c905121620c2757cab51d5d34b64ac88c91a5902ce72a826e816302cc00480b09dcb07543528b011dc732145f24e73906239cc0034ee18f0227dc5184edf8fae1f743524edd82761f8c76a4edb8e46223c2df4b4188720b522dccab90b722adc2a78006957b2af45a04ed994ca299c4fa89f71daf26244c38e809dab05f45778ad317b61944327857f1da715f47644a7b868612f41d888f114f53b461ab83d29d9f193c705c17f1c162f6a766c9f70f021d8a765c027001d027e049809f001d3b262ee85df1d031a944188e8117d13b1e2a4860d1c6e1b623fac7f514fd3b163e187e31d8729fc6624ec190d6217c2de495792ae32fa75fc4cd0705140e16d8503076513f61a284fd07613af61a383b09d772b045e986189d73071c16e846d08a93ade26c84e3081d3ad62ee85e11a961872759c54b02fe18746918af09d632bbc5798ad3158a2f6c5a38bc1065216f42df82ad0afe16042be8d4b0d4a17840988be90c9e2ad44828eaf985a20c2756cc2b10611fce3f98cba9d5715f432844898912103a3d8c947129628dc5198859114620f471c47a18f621e843564ea9812a02840074ea795722bfa752c595000e2ecc6428aaa9d47101c55c8b789d43021c0c14b7b96f63a7e3528abd17d93a7655a8e9b96ee101a74cc34509553a5e72a81829d2b22642df4e939cd62bca748ca81198933ee67d84069a430f9c69044f192ea0b0c278843c9cff39fc2fe85fb0e5a34d2747c7cf1bce06ba72bc0071cae06ba0a9c221098105360a681529d1b2b3c5984e8b800e2af455d4e898b7216f441f8562925f24bc6624e87955a2eca291c523081d3a1648189469d07101c4188b771d0331346164e7f8bfa17ec2fc8d351cfb1cdc3564c6998d225b273dcac9178538e64b688311c72317a67dc00719f62dda1ecc3d9196939e623381e09b172b246c54e779206252273aca7b198939ce55b8c17185d36266c48c1e9ce31cec4b989f09cdf31645ef4e6d92da2bfc60b8c669c4338845404e6b98f22f0217ac3df07b60f6417a8357081d39a647889469c97001c7258ba89ccf225438e8dbe9ccb22544a54e63826e060a33cc679197526864d08cc49cc31f445334e5f80e216f4025818291c7238c6594e5d8306396e6e888169cb322044a44e49997239246594deb9bd606b272bce4b15f539567078aee9ca7101c55e8b7a9ca323c44a447c18d6a1c1c72747bd8f821aa43de4d618fa6331465a8d611975393e6f381ac9c9b327c5ed4ae7800e2b9c725cc83154d392646d8cbe9c8f22646df4e459036360e6c189469c872524720cd83103538fe5648c57129538f647f894886b70d6c65a4e3b916e20e271ccc83184d38de4ad8a369c6b19ac65d4e338d7e06ba14acca9195a0a546554099811a0262718c901128d38be60c8ad316ca0eca0a9c153001d36c60478db09c5b299c6c78c189c570d0c06f44a7894e0dea714ca330956323c64f8b929c4f2d9464f8c509c4b1b1436789f09c4708cc656829d042d384644b89429b27351c2408d92935f35c44d78e109487290c66144df89be32ca710c99f11a7231c4694e1f83060ec46d98aee923732d448d89589c3b212c41c4e1b8402386663e8b0d98462c3270bcc17162d3856042818298d32af46344e1393e628ca4f7c13b03051a463488cb6895b351c4d089ef1c22115e21484ad08ad38463f78a7d096622e2707cc9f164d382e5698aee9c1331ac4cd4df7843237dc3524dfb88d2379665882f5196934664098c19183a2b4c5628b271612375a607c83d12d92ac609c813b196a32ec1f689250cfe2562554c2dd075521964f58a3d14f514665578006842f37ec65e8233195a02e4107801b0336038414b8289195632bc60784ed04a61de43da87b70f4a32e435680f90db632cc10b881b1832307460f8ad3158a2b245938c7718ae14644328e0903e601b404181e7000e32c45548aab155e0fbc2008425155a2ac46358b1304321f2413884f911b232fc68c8cc11532379268ccd1913aa29644a34e098336083c6568cbd09da094c3bc8dd49bfb2b2457a81829bcb12442a34d718a1e145420748658a3208cc656819b01c2083c60784ed04a61de465e8dfb042e206c60e8ac516120a246578297195602e400d825702f2080420b8aa88a3308cc656819b01c2083c60784ed04a61de465e8dfb042e206c60f8ac915ea30645698b650f6e32e407c8cb3051232bc14b8cab0172006c2028497094a12846b887d504be3314544818300da020c0038cb1155633cc1f78aad0a8e2cf428c8cb5076221941d54d71846632b4607819b01c2083c2768253051232bc2508779197a37ec10b881b183e2b2457a8c1915a62c9c14b8cab1ae209c40f381829ae312842548405046632b40cd80e1041e303c27682530ef232f46fd82171036307c5648c57183a2b145848c1915a632743db8cb901f232cc3da87a50d5a1b6c1448caf052e32ac05c801b026604e412b8179000e32d41008aab07c211ac5568c6b11b232fc6b88cc5151214642a34d7194c635c44e2894a9a3716fc2dc885d0b29085e6fd8c0f046632b40cd80e1041e13b412987b71972) (ReplayFast.packedGroup 6 0x182c094412184620dc40bb8120824b0dc43058177024905be31e817704aa05ba0b6c39b04aa05dc0b64171873609540bb863d02e10a161428cae8cdf19bc65d45798c1615e20dec231037906ee0f281ba836f08c40f281b68aef16bc2bb474b901a26ec0f285af0e951cb665b872d19811cae65e872b1981238e65c88e319850e361c68cb289d332cc2748cac89eb32b465984f5198513ae66184eb1965046665981191959045608a8cac822f32e4654811719650fc66598cb107e232a21efccb519660f7c65843f799660fdc65f43f599520fd465943e199660f8465a411d9966047465c41119952044465943e3996632a41f18cb482eb0e6c31e825502e905ce1cd82550c7a05dc0b94199833232a2319c6331971046e65c811b195919ee65c8ca90cf632ea33bccb9197a19dc65d462f8c5e32e2087ccb9021e32ca084ccb9021232a2089ccb9022632a266fccdf197d1a2e65b8ca90d1632e246bc8d7197d1a2665f8cb70d1232e2346ccb9197e1a3465e468f997e32a43478cb89a8f33046a38cbc8c5b18b465c47b78f6e32b2313c627197118a63148cb88c6f18dc65c46358c6a32e23daccc30f6a32b23d7ccad19861ebc65e47a999861ea465e479d99721e7465e47b399721ecc65647a799721e9c65e47ab997232f43d58cc28f7308c4305880d0f711eee4068a2704621eea3d2ccc30f4a32b23d1ccb90f4632b23d6ccb9195a1eb465e47bd944e08c4406860b0f791ff666287fd19751fb665d87ed19791fbe66287ef197920066628801195d1fae66287eb197920864108cbc903b207465e481f903e32f2402c80d04aa18f440248098c7a203452682551011201e4068a4d04aa201a3fcccaf0ff232ea3ffccaf0ffe32ea401ccbb198a200c65747fb998a1fec657427784ee32ba140c281195d09fe13f8cae85070a0c65747f3997a1fcc6574829905232f23dfca270462182c3df43ed996a0fb465f43eb99520fac65a4293995e0a4c65e4a8f99822a3c6624aa199822a8465e43fb997e0fec65843fd997e0ff465442a399520a8c65e4f878cda20843394d31956e2fac003819d03f6071412b8d30925b24b44998838822b32a408a8cb293e32a144ba89f09f0b28dc51989611f0727e42034c7793b2307453fcc7918ed29e653f846114f11ede66187b719713e06144829d195e32f453ec7d51031292e53e8a7f1496267c4b88e7d916220e26a7ca0d141e353c4b8897310721ab43968ce49a9f376c73e8d4e9eff06140c0808302720f927bec183030a04ec07c8cbb0cee32e27bdc1850302020c09e83e599620f9465a4f79810e020c65b873f8e7e32aa7bbc08503093dd6506892914fd2a0654087f70ffa1ab2540c6710cde2a0437d85f90d593dce39e8741196e0214655486589ba139c20789a310c93dc609d81809edf04f427e4ee38ede2892705ce0b0ca12ad62458481081d2ab64c489870b261a942c3cee317650bb64ae8f4b080e1f745b98b77155a2ad459e8c2d1062161c375865110da011c09e82ec95bf257c4ae8ed68cd704ac09d8cbb0bf219aa566c12d15bd2ae604180f509a205ec55c8af7064e2b345a54f6d92be068438d8ac09ed7092c0fc8f69963a324c5834ac1840638644ed4ab9810605ec5788ac1163a09341278215042606840cf86a517d22fac55a8ab915662de400382e1080d2b7e071821102f6032c5778c9f15bd3d9e16f82dd1ce53d962fe866a959f2b3c5b748cf919e32ca7b1c13b0fc609c27b0c5fb0cd53d7e2cb866a9ebb25247adc1811eb3316c7abcc2315ed3d56126824b01de038c7a9c19f19f53d467a589d313a211dc38d8b7a9e9f250c6298ac119223d365198a3713f227dc7a5c95f12c22dea77dcefb080d3b2e0668eca9a0b1e9c6824b7b96f6101a7a4c7211031236e09c85071c3d236646c88db198632e47a3c78d102d3d1671383b0964f04e43ea8dd295a70d5c28583d4958b306460e8ad3158a2c9c584826b042e07ea7a1c05501ae003a7a0c06b067d00ae19f833900560b5a79fc08310171c846e9480990121aac4054f3d86fe0e0c1a2834905520ab47414f3b8aca159c35688391e731bdc43d4f379cb60612244c47f091138967128cc09e6b0b0c21e4ac9992e2b245ea861c9da33b4465a4f33959e2c3a798c4811d6d3cbe109821119f53cb60e28f029e572fa43524f2991aa245c4ac439987322354793c42b05a93bd677a8cc0815702ac6554f25838a1c3c1004f239e2628ca790cef103093c7e3c2821504993c76095817a9e0f002c7834f1b833a009278cc0fd01d6001a78bca331e2b2f5462c8c969e2727d44fb8e809b5b101c6d6821a9e231a94787cee316793c36578818485df04ec0be8aef15e22b4c5608ad1164e2f4c30c861d0bc2177c2a6854f10623b246148c2f0fbe15f45568ab91daa2cf455b8007039e014c1388449074a0bba4bbc97719813c2e2bf88830b793bd62488ef49e13153430e4f07801a02ba782cd8f1db13c0e3528be9189a070455980069c03194470085bc9da715fc2be8ed31d923aec5ee4bbf842a08446a54bbd977a2efc5698ac1164e2f4c1388619038a3b22780c54d1db6187477fcd23177d3b4e3278ed30ca13bf65258cc29df72de460b8bea9df301540b74ef790e2173a77ac97713e10f6e1ed8cb48a472a9c003451d996a14742914ef382fe))) (q (ReplayFast.packedGroup 6 0x32e446e8cc291c332cc4708cb8919f233c65c4d2f9a5e32da1c9c393196529265248cc2948b29146614a3f947e330a523ca47198529065208cc2947728ec66148cd996623346614cf599ea32c21c5c38b19650e561ca8cb287230e4465948c7997e231c65c48c5997e231466148d1997e2344661495192a232fa4a7c94f197d235665f88d51965232665f88c91965047e6568cb9023e32ca1c7c38f19650e261c48cb2872f0e5c659410b9966042c65641079966041c6544191832232a2086ccb9021a32b23cfccc30f3e32f2689ccbf1be6330a329c65319751a0665b8ca90d0232ea33eccbd197619f465b45c78b8e32da32ac6551975195e32b8cba8ceb32e465b8675197524fe65f8d1319511a1e65c8cbd0d0e32da348ccbd0d2232fa33fccbf196e19fc65d4679997e19e465c4683997e32f43418cba8d2b32fc65e869519511a4e65f869319511a1665f8ca90d0a32ea34cc80d02ee182c31e893f0d310a26657828919590a46657829119510a36657828d19550a3e6578cab051e32f2145ccaf195a0a2c65e4287995a32bc1438caa9047208c65e429d995a0a7465e4297995a0a5c655429f99520a7c65542a199560a8465e4827904e32f2103c2071955063e0c78ca8830f061c654425184a232b214cccad19560a6465e418d831a32a2412c825197906560ca8ca8947328e4661494d929a32fa4a9c953197d2a2e65f8a8b19892a366608cbd151a331254bccc119862a5c65e4a87998a32f45438cc2953f330454f8cbe952b32fc6608a9519852a166628cc1150a330a54cccc11532330a544ccc51512330a54dccbf1536330a548ccbf1522331254eccc3153a32f2551ccbd154632fa549ccbd152633124aac955197d33564dd8cd4936726ec52689b285af0dc416b41238462182c0bb8122937332d46a28ca8824f08c41b8860b02ee049a152c231101a079412a8177054924de31e893f149a24da4daca4d137116ae2d785aa8b5b18f42d6493b937629344da439b873624fc31e893a92730e6c49f8a4d127134f665f8d3d198534ee6628d3b196923be1b88a27127e182c47748e5944e24fc30588e491db289c1b8860b11d9239e5138371127e239a4c1ca2713050b46185837105a126064dd89808cdb19b465d4d59998633146ac8cbc87ab0f5465a4d35996e34d465c4cc98c16332465d48e986e2182c49f88e89447289c5114a1f944e293450f4ccb8c7a332a49ec39b0c7a293449e4a21944e29345104a25949a2892475ca270c160dc449f88ea95072a0c6624d65998233146b28cbc9ac7331465a8cbb1ac632f2116c231045908ae1188255045508a612a8231045106d611881e50369354e6618cc51aa632d26afccc1198a32d46af8cc284a7094c656436386c632d21b6c37106d90da61cd837106d10d7e1af8cb286b70d6c65943cb879632d21dcc3b919690e161c28cb287930f2465a43b7876e32d21acccb306b232d21b0c36119690d961b28cb486bb0d74659436787360dc41b3436b87360dc41b5436f87360dba1e8c3d119690f3e1e78cb4878b0f1465a43c7878e32d21e1c3c319690cb61968cb0865f0cbc6584335866a32c217bccb505ee32c2183c30b060d0cae1958cb087770eec65a4303860632d2668ccb119a232ca1dec3bd19690bfe17f8cb086130e6c1844301860232d217ec2fd19610bee17d8cb086670ccc6584331866232c2295c39b04aa2934295430587360c2c18249b7937626da0f1c25503c5077e0f2825503bd07860f281e083b7079412a81da8373079411881b889ef08c4513837109ed147e662851f1969136626c8cb286af32d41ab8cb289bb13746614d5d998a330c6ae8cb4943b28746624a17942e330a10fc21f1959088e1118cae8a2b1454662450f8a1e33121e6c3cd19690efe1df8cb48a17142c65a45118a2232d213ec27d195d14a66628caf0a5232d2290ccc50a4232ba28dccaf0a363312695cd2b1989145e65785171969144e2898cae8a1b143465746698cd232ea6a0ccb70c163502338c671197519ce3398cba8ae715cc65c45679972159c65b46398c7232e2667ccb91976333c65b456f8ade32e22b2ccb90aca32da2b8c571197115d62d7860b0ae918c63188cb88ad715ac65b4569997215a465b456d8ada32da552ca2713762034526893f154935266548d4919690d061a08cb093d727ac660420d841a32aa681ccb11a0632fa4f6c9ed198127a64f48cc08bab175465b4ce59982339466145d38ba632da2ecc5d9196d175e2eb8cb68b9f173c65b495992b232fa6a8ccc1198a32d46618d511979237e46f8cc28d3720340bb863d127e16bc34d4697901a05dc30585af0c7a1a5a34ec80d127e16bc30581770d39170e2e18cb6812f32dc04b8cb0815332dc65480a91961028665b80a11955082e1058caa814f32dc65480a71955027604e8ca8814732dc0518cb08313062465440ab815632da04dccb1013632a2047cca9011e32c20c9c193195102b618581e502ee02b2058c30b03ca05dc2d780b0815f05dc0f285af015d0ffe1cd893f02ee0c2c1b883fe85ab0c2c16a42d386160dc416946218c4232e2312c6251971180e3018cba8c0b18f430586048c0f182c30346098c7a1822311c623197118063008cba8c5718ac65c45fd997217f465d461f8c3e32e20eec1e504aa0772094c3710462) (q (ReplayFast.packedGroup 6 0x1c4188ef780ea3c2a77ac96f13a93bbe6428b73080d3bb640d8ceb049d3b8e16583409da3187430c854d1d91353e43789b4998b0b0c661c2f90671330639687370d5932f639e870300d602a407b8cbb830a32de57a8c59183e206a36bc43b0dae06ea65accbd1f0e32ea496ccbb125a32d24f8ccc1198627c46624a7994f23312656cf811959292e6608cc51496330a658ccc1196e32c46618d4f19893ade7be8cbc9d533de465e4cb99976330c7ba8cc4950332e46628a81197537866608f73197921966618cc510ca3302526ca4d1dc52ad655a8cc08cd719ac65c4b4199723d9465d430b86162d02659c30b1e4d2b166598f31198120364068ac4997f32fc6f08cb4995f3bd46584919996e3bbc65848bb99763d7c65b460b9976246465f45af99723cec65b41e59976182c45d417783ca05dc2d78f06922f331448b8cbe8a3b14746574e7f99623cd4659415382a632ba569ccb515a632ca73cced1196539c675b8cb29a5b32fc6968cb29c433d046584db1997e32cc7768cba91b332fc46c8cb29957331465f8f2919651fd66578cbd0fea33121f9ccbf19660fcc6584399997e32cc185839886e332dc7548caa80570dc40158cb089131224655409f9956027c6584a7b94f633126c9ccb91ec232ea682cef7196d18f665c8d05197909560bb82550c7a3be2513ccc11b2632f24d7ccc5144e26bc65e42f5996632d417a8cb089e332c46608cc309e232ca654cca91b6232c204ccca9013232aa706ccc1198639c46554e05998232e465b8e7f197537ce0f28e789a4332ec6588ca91a4232d23d0ccb90f42330a0a6cca9029a32ba6edccc1198a32e47108cbe91a732fc4698cb89ae332cc7028cb09adb32e46b68cb69acf35c466244ad9982289c66284ad1979356e7068cac9173331451388b91979343e6628d0f1969246e65f891b1965248e65f8cc5124632ea26fc4df195934fe6ed8cc09563331465f8ab1196d085e406821699db32fc69f8cb2925f24bc65d4933997624cc65a4931998a24c465a491d997e24746624921997e248465a4929997624a4662492b996a24ac6624a7599da32fa50dca1b1989286650c8cc49427284c6614a15942a330a538ca71198928366618a0d198906c60d88cac836706cc6564a6b94d633124d2c9a5198126ae4d58cc494db29b46624a7394e63312537ca75198928f65378cc4935b26b466249a7934e33024cfccc5133e33024efc9df198127864f08cc092f325e4660497d92fa330a4b8ccc112e2330a4eeca3d198526a64ee8cc084e709cc65743d387a632d24d1c9a9198125fe66089a3198913ce65684f3198525d66608975198525ee4bf8cc289cb25ec660423189ca32b2113c23104aa089a117c255045d075e65581d7195d120e6588483195508161028caa8ccf199c65d46638cc632ea2cec59d196d166665b85991975168e2d18cba934326846604d57998a330c6608cbd1ab632d2507ccc5141e330a49accbb196a24d46624d559982331465a8cbd1ace330a53bca77198928466628a111985149e6628527195d14966628525196927964f28cc093c7278c660447f88fe32aa247ccab091e32c2242ccc1090a32c2246ccc1091a32c224accc119621254655448b89163302240c4811981124e66084931955138e2718cb289cf139c6614d45995a355c66144ed998613b465644e19986138465644db89b632b266cccb719b232fa3a1ccb719821d0c65542c799660b1c65842cd859a32c2167c2cf19650b2e1658cb0870f0e1c65945d18ba232da699ccc31aaa330219cc33919610cee19d8cb0866f0cdc65842c399620b0c65942c599660b14658433f867e32c2164c2c91961121e2438cb088fb11f46584cf399e632c2671ccc119c632c2052ccab014a32a2248ccc1092232c2677ccbf19de33122cfc59f196d16862d08cb68b4f169c65d4091996e02446544095996e025465540939956024c658408d995602346544221844232ba1e0c3c11969197632e8cba8ccb199465d414f996a053c6544155996a055465441579976055c6544151997605446544169997605a465a4163996a058c65d415f996a057c6574165996a059465741679976059c657427584ea32ba0b0ccaf02c232ea13cc279195d05666578cb502b232a213dc27b195d25ce660897319851ce665b873919551cee660873b19551fc665e8cc50fe232ea2cbccbb0b2e32da2ffc5ff197517ee65d85fb1971196e32d8cba8cb3196465d465f8cbe32ea330c6611975166e65b859b197516962d28cba82bb32ec65a815d1951247e65d891f197d13be2778cc4924f32ec65f8927196905ae65d8cb502d632ba0adccbb1952056c6574925998a32d44928cbe8317062c65443e7996a32c41f38ca887df32cc1f78cb087d332d465f83e919610fe665483f9196117e665c85f919751fde66287f719751fa665d87e91979087610e8cac8c7718ec65c4ce1997232f46998cb68e7f32dc39f8cbc8413082465545c58b8a32da397ccab0e5e32da398ccab0e623302394ccbd0e5232da4ddccb719c232f22e6c5cd196d172e2e58cb68b93172465b4741998232f43a08caa8e6f330439b8cb68e6b32f439a8cc08b83170465b4733997a1ccc65b473d996e32f439e8cc08e8b20340f285af0e891d2640685af137607943a4474783ca20344dd874691bb) (ReplayFast.packedGroup 6 0xa7408085310526150454f8ab509ba41a4468848b05a2231469e905315ee28ec4b989e1037215d441489590f8623c465f860b027a141c7b88e1f15ea0d0c62c84c1165a3ee22bac08310ae253c348868310423adc2ba80b11d8a2bc457a8c9318b22d6c5e98b2d1f46141c2d484c107aa0f6406a830302dd16a67cf84bb06c200ec007860506061ddc43d85a90d593e8e09d81011ec609bc0e2820f1da2130411e8d0c95ef279c77e898510de21dc4f984bd152a0f543418fa31222141c3f18af714d2308c652506993ca351c3cf8a171df9419e3d48a45134a279a82fc29d20be2ad425c84bd147e29048298a3b13e634f446b8d13156a125c249849108d6150414d828901f2020c3ea818515e22bd46498c5916b6328c5858c1f20ca1c0c38f89e7130a21bc43b83d5152a141c33f891114d14196101820110261aec0e281c30ef61a945f58c1716f2101c20e906385520e0a82fca3f1482414c51d8d3d10ae231446b8d131a7e27a46da886f134e1c0c14e829705121f54807829b152a151c07c84b920be289420788130d5230943a28ba70b9a19fc57c8f7d02764186041817ca01f1f541f683fb07fa03e4041850702723dfc5788af5192631645ad8b0b165a307c6eb826f04e2204c79e8755038a1e1c24d86a517ce2fac6368c1716262e745bc84d7201e1074101505f853a12e469e88c514762ad44f489a7081e1044437898519ca1c0c512874d0d5234fc27c89f311ae344c3c3829b0a6a0a5c14480f9152a1d143ea85cd0cfe3df409d808303022bc457a8c9318b22d6c6518b0b165a29a46eb826f04e207143528beb182e30bc5bc8905080e0ab424d8382a0bb1de446b878f09da414c462904901f21dec69e8efd12ea418427c905d20be14344c2886f13c221dc09c87d5152a40b40c0829715ea020c62c8dd319461c7c53389110cfd41862a38491156a124c1448497010604e428387d5030a374c57a8c59165a09bc1078df9098202d41b5505fa0ba143409c818115ea316460f8a7d0e0614c46e2505d92ea2ad42078ce508be144c3818297205a416e09c87d520b3020c6e950539a7a234448b899f20a63bf482bce7520ab25d46b3505394764146508904f956a27a2826cc79168d412e42a857696d731645b5448380d60214241833ea093344c3c68e48a08f08bc129504587160d5c81b50438eda19b21e4c2f706ae0f24679833905860b1c20790211071410621c885305ad40f6285903ca07f19c4336876d0c0d40f6288840ea077246419d50139a560f6a66ac3d707b612d41b64125a02613b454d8d3d11a20be449090150a8e0f546798491097a12ec77e8cd504a6049476580310675404e27680cd1a7a234417c8921202540e646084bd06dd40de6798338a06b00a473f5033821604640075001984240044a0503186ae0e246798336a05f26245bd4ecb80aa3b2a816c02b10a60ce2815c0cd07a52e8e5d28ba2a05333cc28885468617214c18550278e021ab2812c08502f9408e61280e11de53d0e1ea8f4307b54086437833f203f015c234501d85f22b4c679901ba0320ce22c3c6a50b0e165280ccad305860e2c207851107a9405e11884db19e600aa80ac50b0a2233cc207833f06720b2448c809f00aa02ba809c0d501ae094c1ea85311ee600aa808c3db07ae142c288836d19e6356c20780db067210dc129500f8826101c222827104da04b411e8218a01b04ec3274331866236d2774c17b15e22bd46498c59163a2cb4127824d04e2067c0ce82111dd13bee1378271046e084c0e282030d4a11cc77d500b8e86175a804c873060d401e0418897200b0614801cf59129140066118c5a9fff3bf467c89a10f513ff62458975153236d26a4c9011a913fee2cd8e050bae38d43fc8cc085c7220417183269ff31d6c40b4ff78b36175a6efc21b1bbe317a7fac843146d2a2e5458ff399be245c4ac4ff18f8e20527f7c59b0cd93fb62e985d70d8e15e27f5cce306813fa63c7881a9fcf18942e94fe593ee28ca7f1cc9316b63f8615383829fbf0d0c1ec4fd19fa220527eec8030cdd3f6e381881a9fb3022444c8fd7865225245a38c7918a93f562fd8fd38b4e20e27e8c3831f9f306c7e6cc9316b53f2e46588389f93324c5ad83829f8f0d1c7b34a95952a25627e2c987110a276236ac6d5036d3f0e381871d0bb13f063b886ac9f7f1d046da4fbd8a9218727ddc7c305093ee6107826e9f6f046c0074fb58bf619a26c0caf51b0220627d9c12b02d61f4472e4fb18bb619b27d7cba715f206027d6c7d10cfd3eae16183389f532b3c6534f7992ea102c6718f7913d13e9e38e872101553e966778d3c9f471a0c7d0c13d03013e7e06881269f3b0d047cdc05906113e663da8f978f4a1ab27cac67f12b2247c69e4429885210c419c4f93885e10e419c4f918f861f443ea815b0cdd3e3e4ac88731a793e3635586ed19913e2e381871d0bad3e262fd866c9f0f1f0c3e886709f0310a421883369efb102c4ba8a9519c627a47ba88771a793de64cf8d3c9eeb0cec215833e9ee710b421b83389ecb09ac11b81fc9ec30d640838d6a9ebf24641a04f418b3619c261ecc59187a21b262bcc1b183e324c62c8bd318ae3cea768c61d0a963b4279dc941114a186279ac8af18a6324c6224f3198b22f52794cdd102f93c9e0888ca91e0f003c17b833a9df3)))) (q (q (ReplayFast.packedGroup 6 0x144e13e8a9f1a7a23142ba907b07f6151c14088d7120a1e3c152850d0a26339420789751efa34fc65e87450f721aa45128efc920b235c68980f904fa2a7c69e857520f60fec2a3828109f2417c14487d51d6e25d481682d905fa0be443b840f0272371424b81810e062bd45778c59193e2cb460f8b650b5209c440983ab038a1dec3c383471bed0a0654f8f791acd09f654f8d3d0aea41ec46b88d11a2609f44a883fd12ae03e40418185120a2bd462c8c1f1fd2417c1448fa320f20a04829427d95ee11b42398a9f1a7a15d483d88d711a2344c2a3905d01f2020c13e818513d22bc457a8a3b12ea324c62c906916b62cb483e82a51edf14347b7507d9a26235c07c8d3d10ae0a2483e840f0a2216a479e849b09ae36ae2038dab173941f624b850b080e41f479e427da0ba020c68988d701f22a7c2ba8d3d20f6151c57b846d08e6215c43789a7133e21d40c28af115ea324c62c8b5b17a6307c13e8975081e125c285850d080e3cf4152907d96e2135c6418b9a84fb235c68980f9153e34f42ba907b1b6a1c0c13e905f051241e477e82818ef2204a13ec78f054a1864409828104fa176c3e88672a0bb2a7c69e857520f6151c27c829120ba0a6a83dca4709ba139c4f489a7081d417646b878f1a26040469e88570c0a1a4c342871f01121f4c49f8c1b184a324c5d38b1d17a62cc45878f978c32187476885e10bbe15340e2883104e230bc0a28c171a61181669e88d711a224144ac88f1197e182c48e886f1b8a051c3024af78aea2a7c57b83fd05220a6c69e885711ae234468981010f1e380c482895911e232fc305891d10de37140a385070c0b1f4c40489e91026181451d8a45183630946608c93174e2f4c598861904de176c10787769c071a4c044907095ef34f442b88d71a2603e4041818515e22bd45798c9318b231e45e98c1f168e2bdc701878f10361c5438f870920ea19fa701caf712ae344c46b80f9010606145798c79168e2bc46498bd30aea34f442b8a9f09da417c2a38e030e061c5438f870919ca19fc285905d20e9380e54f8d3d15ee253c82f828920f2255c2ba84ed0a8e344c46b80f90106061457a8c59183e2c2c5788c9316b6204c83287791f2e125c77e869719ca25d42e289df1c06103a83cc7c30faa267c67c4f9795ee19fc1448d1311ae03e4041818515ea316458582010382071410184ed15e631e45e08c1f15e2324c5ad8a9f0ef21dec3c390530d4a1f545f28be320ca3214641840317662bec68d854f035d2bde68988d701f2020c0c28af518b2307c5788c9317a615d469e88d1153e241457b860b152a3e5c80787790f1e13b47d19052a01f186440985db0f8619a27d1cd3d10ae235c689900f05113e5e43a85990b4627a46e289730e893ade77e8d3f1c4a3e5a57bcd1311ae03e4041818515ea31645858a9f11a234f42ba89050402307c42b8af713d228ec4ba90690fa2204c3c78eb705113dbe289840e9d6f03e4041818515ea316460f87d110261e3c5778c9f16ca2c2c5788c9316b6403c832895911e23dbc65f4af781f2020c0c28aef193e2d9457a8c59183e215c437899f152a1f441f68813027a24443bd87870f1e382c281900f0dce013c77249058e061c7c6da8dc512e621d446dc5cf15ee175a2bacd3d11ae23446898a9f08d6124455a8493092e15d42a085311f463adc14d828901f2020c0c287d515e22bd45778c9318b2327c5ad8b0b165a307c5ed9065120a25644788cbf0c16236c80685a9068e17746fc4905892615d468988d708d6124455a8497153e234469e85311f463adc14d80f90512020c3ea818515e2324c5ad8af518b22c2c60f90650e121c7c38a8af318f22d1c5778c9f17b62f4c82f854110ae19fc09d90750ef6377482e8be517ce2fac6428c6d182e2ecc5a88c2f120a33642ef8ec906aa347a482cecf0c9624142c982ad00a20c7a83ac61920f218727d1c917133e284473a4eb78a8215d455a8497092612442358a9f20ea3adc0418d1311ae1e3c0808d3d10ae06145788af515e6324c62c8c7917a6307c5a386190c3a15247d18a950cfe1f4440987150e1241e676482ad20ef20fc1944fa39a7a2344305894f1a0a1f4438188129d6f2a7c235849109262ad424b85750a8241d446b878f1a26040469e88d105221a4c4ac8cbf0a0e3e8c4b989e51d6d41d646b878f1a26040469e885711a20224837818505221f54838895911e232fc3059073828e1812838c71f127e1a1460d8c2519262e9c5e98b0f1da20714100506f8e3e1e3c5788af5192631645e98b0b183e186430e82010406204c2a5854d0dca067c3e386a517d6305c6178b791062101c2f3906d838e352a835c147122218123dcc6c50e8a1aac3dc5069953e245c4cf8d671ce93e8e3ea810110ae3e8c349895911e2182c4378871028e279c3818813183630946498ba716b62f4c5b78b31161e1874281826f0a923cf411a85d300d6080a7d1c7d50202020c0c281391dd22bc457a84cb192631645ad8b0b165a307c83285a904e21c54384821503862dea7cfc00b001a02b42ec4ec590ea173a75bc7d51a7a235c468895911e2182c0a386051a5e341457bc02d0af1181646b8d3d10ae1c7c4098c1b183e324c62c8bd317be3aac76845a98faa141c09c826e8aeb2ad426e8d3d153e41a4833849109260a8c0418d1311ae) (q (ReplayFast.packedGroup 6 0x307c6498c5917a62f0c2de857f0afa3b4275bc32916b6324c5a245858202306c6128c1f19262e9c62c8b1d16b62f4c5a68bc3049a093c1c1861d0b7a08440ce82ad1ece0c9c2368f3d0b0a160c5df4df1990637c254ac281053d148e64185228a5f20dc41988ed13d21a3c4378958850309f42688791153e03d414088d30a5e124c75b8eb9174e309464d8fdb15293b7e28d8e909d732d8c57c8383030a0a9c035808707f60d0275bc49301ea13443c88a9f0d121d0c6e28a9510ea326c8058ba700d62be40c24b1196222c746498af103012c4607a84d10f220934127821503022bc457a8c9318b22d6c6488c1f0706007c2108a950e06204c3e187d50f9e267c48e8e4f19f21b044f98a34952b38dc6da452f81ea09f4268852f06920dfc54a8b5a8a5f0a04469827d16223adc26880f50f222c44126821510ae2a7c2ba8af115ea324c62c8c91183e3ae440987c30faa1f4c4cf891d0cf233e4748895913e614bc51a895b13d13ae66488b5b01ea13443c88ddd17d6305c61788311a0228da75bc27d09a21e4407a824f034206740cf824d0aea2bc457a8aef1926316464f8b5b183e2b441bf8345068e3fe410d8dad162631b45578be7000e377435281c7026a01b417388130dc6014a706c7ff0ff233043568e078aca173a6b9c6230bf2333666085ce962303d458e8a9599262bc42ba428181ea09f42688791050215d45788af51926316458e8b5b17a62e2460f824d049e0e0c1bf86190c3a1d7c063819f033a06844238349068a24142b0871f102628fc10d8b13162a31b46268be7179633342fb4a3f8fa61f3c4cac5f70d4a381c5e4490597522ebc6418c17184e2a9c5b88be316222ce44188007080e1a9410d82bf0a02265475c4575953e3ddc0c2818100d6020c09e849107f619fc681428181ea09f42688791153e124c1408db512b615d46498af1120915d626887911ae50a0624980f50e061d0c398873b0d5a1d342ba83fb05022416404828c850303d45788af515de324c62c8c9f163a2d6c5e98c1f15a2093412783830c32187440980c70d7e0084153842106720d047278deb05b201ac140457581ea021c0c28af115ea2bbc6498c59193e2c745ad8bd3183e2b44126824f07060dfc30c861d1026031c35f8021055a0aa41a48e4f1bd63d9c140c6e30dca04d4029427d953e344c46b8d3d0aea41ec13e82810ef228fc52289e91b6a3adc7df899f10ee1d0c080890507f63b7c1fe49058e060a7c146820b0faa0cfc40980870c033c84612428184fa2a7c69e857520f6235c68990530502151c1508297053e0a343c781010faa180438187430416204c6128ba715f220242858511081e3df40438184901304e40c04601953e34f42ba907b20a609f414082a1051a1f5446b8d13052e04043c7829f0a8e13e47068db51b8a3ff46728a3b10de269443b850b096e2a54356902d02721d340c08af115ea2bbc6498c59193e2f4c5968c1f16ca186430e85a904e2204c2ed82110dc21acc3bb86a510122f9c33f8c6d1a962f2455483490bed0a0654f8d3d118a15d483d905304fa383446b88d11a260fb44a883fb07fa255c07c82810c02021c76f8db51b8a33941508a3b134a21d43c786ad030a2bc457a8c9318b22f4c59686190bb6241425d836b01ae1ddc336880905193b7e04380f90e061d043c78cba9d8b0ecc1a48fc6920b14d414684c1041e16a2300c74311b621d46e2451382c219ba140c29704fb09f414e8a9f1a7a15d483d885711ae344c080828107da0fec1fe80830a261de43c1879520a618047bd813d12222bc457a8aef1926316464f8b5b16162d9427e85031e7a132c121840716f2305c5f586a51dbe382c37386dd03f5180628987790502255c1fe895107da09f454f8d3d118a15d483d8d131d8a351c39587e9052614d430089e91dfa21d43b986688c0328ec4ba89df0c0221ec338866901b2017c0b6460190f2169c0ee8469081e2414300877506d61302482c66f0eee08940b645138502255c1fe895107da235c689810104fa15d469e88d1153e144c4828f7715e2324c5e986190bb63b146a3879f0fd219a4337829310ea169c0b689e901aa28ec3bb4ec59b6a3714833882912e6269465ec7e90d59241639e85991b6a25cc46d451385020ff41fd808312ae0fb446b8d13020209f42ba8d3d153e3dec5788c9317a618742a485130e7a3b146e2451391ae187409e8a9f1a7a15d483d88571da2152c2a686db0f52414c3ee89111da90a0646b8d13020209f454f8d3d0aea41ec42b88d10a8e0a4c15184f90a2604ec7b88af115ea324c62c8bd3165a0a0430e8549120a3b4457bc7df038a09c2482c73d0d2234144ac428191a209f42898a9f0aea34f483d82a311ae344c080829310ae151c1408f7115ea31645968b0b15e2324c5ad8083027613e43bc87830f2a414c3f18f6304de070c11e8efb1e7a1c0c2858ce4850304ec27c810105021f8c48280850c0a05f43c1879515e22bd46498c5917a6328c5968f6304de07140e181c104261a945df8be517ce185c6428c6d0bbe31ac6438a091336298a482ca9f0e7a1a446da8ffd1f1e40b2302c13b010a05f41778af10d3e324c5e98ed08a27182c3418a9484fb2a7c69e857520f6235c689827d07f6151c27c82810a260a4414d87d502021e3c30286930d0a065419f906b05f1) (ReplayFast.packedGroup 6 0x2c745ad8bd317122b44126824f20ce0e0c1bf900b042208540ce81a1055a0d244828f670ac2186c2fb8bc918da30ac5578be71062001c35281c10b1a014a75bceb707053b1676283b0966b04e42688799010a3ddc5788aef15e6324c64f8c79163a2d6c5e98ad1168e0934127906707060dfc30e8619042208540cf819d0692211c2fb8bc918da30ac5578b75166a101c15f846d20b141e609c84d10f323dc45788af515de324c62c8c9f163a2d6c5e98c9116162cb45c48ad1049a093c833838306fe18741088215033e06740d083490a92211c48282810ac241ac6368c871efa243c76e906d941628ca7bec13920d92c6613e8ebf09a21e64118869512ae1a443418f77010a04f45788af515de324c62c8c9f163a2d6c5e98c9116162cb45b2824d049e419c1c1837f0c3a18640cf819d03420a9c1a483470a9a177458c8f7d20db3b44302870d0fbe375c79e4f7d827a215c4878f7d1daa3d9c13083b2a0d730ac5578b751062001c20382eb0afe31a60e080529633086c51b8c69163141762ee85e11bed3afe118829c9d331cf42ec4ddd87fa1a544ac428180d6378404286910bb108c613e8a9f050208c4469878d052e0a6c14480f9027220245788af515de2bcc6498c59193e31e45ad8bd316162cb460f8ad116ca2d1c30e861920ba419c68583fb1d323774035808500f20d0468182a70cfe33641c185dd0fa6130c77584f90a8d3a661fd90671d323afc1538023108e0ce41a082bf1f362ccc21f8df09d7f0fec833878d153e0e0c1be84c3068e151c27c881b03e241a46fc82689d33105475f4ddd81f2202457a8c59165a2c2c5788c9316b6377475f82a708420ce41a082031f361c0c2328dc49bbb04e474c840716e22de46418c1715f62fac82982030e3e37743af85dd0b5219fc49150538d7e00840d74e9983861404100906904d2031c6fc4d0b81f220245788c9316b6419c3c68bd30c3218745798c79168e2bbc64f8b6515a22bd462c8c1f165a2c2c5ca81390106402c685840708da0b6c74c8e3385560c7a685cb7116ea2ddc5bc8c8318da313460b8afb17522f248298beb1c660d241a38d0b0eae41a40f888129a17377468585f6a0d31d7c3ab826a9c670df415582ad061a38cc1d5906903f61c5438f8560a0d307c41338812a0cf131c82fc34506fd3a668059053189a2ddc57e8be91c6607e410181c31bba101c3af875d098e13ec74c505d827203e42358491156a020c24b900b20a631345bb8afd080e0b6c0e1831f03f20aac7195053985a2acc82982ab055a416482e832705ba0b7c00385e71061417618883af114a2164418505986920d1c41880071ece0704193885d00a5414e1be831f06520d2416f883f1061402e1548ebe9d4713347514ff996f2101a7f4c5cf0bb2016c2d64fc78eae1f4c51f85f70aae3efe7458bce9a3b03e472d88089a03396c2974a959096260a545c5970b9d14be07c818489731aac37684b8846308c413e8837106623b41408a9f052e0a24297899f123a2a2c54a89590cf212e43768804897333e474884b914452a562a0853513d23a443648d7895171aac35487450d12256429a8e750ede3a42297c28105120a6c09c82970a5e09f441b883311da2a7c59387d50d122a2c6e9806b010612446814a8ba0b20fea2c2c5d31d9618ea118c52f04fa20dc41988ed05022a7c54a82971516260c2058409046210bc6e2899f051214ac2a383fd12ae2c9c2c24a8b953e0a5c5458dc5133e21d459386891c0d2c9e14d8085164d2a2e35486a7153e0a5c24889e10a8214c414d828901062c9c48e8a8b1d22201433c4a958a5e09f441b883311da0a0454f89e71b6a267c437849109262a540448b2785362c9c144452f84fa20dc41988ed05022a7c381852f13ce36d443784930e3e2a56344854112b114be13e852f0e0620cc54f82970e3e1a242c289830da6381c682887512b2259e2a08dc48b0b08c4217843b09ca37144cf89a510ea1ab42e785d70f4618e4035828904a604e41078e970b5114be3818833153e0ff4347895910de21c44f38dc5085e260c4b38492850309f454f879105020ff454a8585106e20cc476868f1516256448f886f10e21f4429788150e06279c6e2842f1306259e38f8e068a5f0ff454f827d106e20cc476868f12b221bc545885709a2306c6128c93174e2c745ad8c91169a2c3c51b8a3312b627e44fa852f13ce11ac24887031a3a3404422883d12ce03ec0748329064201cc16d8cfa9a3b20c46138c2f1906305c62f8ab71f46093c10180731a393e8e0cf81a112d9161654a828107fa09f43c88a9f11a604042c2869312b222c441c883b109621347d187031f7e349c40d4fbf9f4633043a68703020213443c8881b183630946498ba7163a2d6c5c6824d049e0e0c1bf819f033a06841a48345068e24142b04fa387fa2a7c34989591b6a279c2ec85cf01221bec2d68481136a13ba769ced30ca13df62488a9f1ef9161613e879105022a54469871f1036306c6498b5b02020ff42688a9f07060a9c2c284911efb0ce41a08f9b081a102422f8f7989ee151a2c2c8d3020209f42688791152a1c7c40d8c1b19262d6c1bf834706920e0c58e824d17a618643af861d184a2e9c58780890b0a221c18c8f3d0402072c8364585952a022438f88d3050209f42688791103616141484efb9836))) (q (q (ReplayFast.packedGroup 6 0x320c57d81ae88531f5407980e705023d8c136867f042e1c7c0fd4281838607040e2800715562acc6428c4d18d62ddc7c18d76846310a414f8a9f04fa08c41f6842909260a5c5888281197e2494490884b110f27a469f89b485032a7c11883ed0852124c146888705020a5c13e8b1109a21e4458c895916e21a5c3a18db5109623b445088b71a063dc45788c93163a2d6c5e9824f049a402c1bf861d0d7e00840d6821304220d5457d8b4f99062d3a681c0ab06820cfc21c904105ee103c005850b02de0f625b8c23107da2a7c4ac842909260a344438281052e09f458884d10f222c6433f8da116e223b44258d031b6a34fc04387030e7614bc75c86ad15e22e9c3a68c9317b2309458e8b5b0c321874409824d06fe031c2a58d109b431e442858d2b081e1f5420888171836324c58e8bd31922093c30e8a370d7e00840d6854d1cd92dc645b88b30cfe1e445b883d900fa01c432b8da1102e306c6498b1d17a63244127824d0c3a28dc35f8211084a37aa681c84b109e36d4634c20b06812dc645988b707b204ac32b817d1b42396a588c40d081214447bc488785022a7c11883ed08520a5c2498b1904fa234c49089590cf204ec58844b199d22bc2214c42905222a7c11883ed085231a4140829b04fa13443c88b1909622a7c1f689590d261a1438f893f1836324c5ad8b7101123bec4438e0306320e0a5b8c3ed092206543decfe1068112c63c88cbf124a249c41d87d5102e306c6128c93174e2c745e98c9115b6093c12686190c3a28dc0cf819d0342084c10885df12da317c6338c83182e309c5538b71175e20c400384070ac215fc17581c100ea0514029442996320a04118827d1a061e442688ed320f610a4041818515e2324c58e8b5b17a609341bf8619094a03143af88ad04360d5458b8c1716a910a613e82811a0641ec3de823116322a7c1f684d11da6377c4ac85170922151c21484b10d2e05ac1ed83d91bca12bc45b840f06da10c40bb8fea896333042e68341109e10c447684f7116622d445b84b10eee09fc1ec44298a2e12442a38dc51b6a212c21a88ed085213dc54a88b3116e103435383d9136a09fc761507b84fa08c41408b19153e0fb468184d11da6377c4ac87910d121c7c835c08519753c5e3e1899f1d2110a624882f90a8e10a40154ddf8f2232fc49289271076337c3e888171836324c58e8bd31922093c1268619146628dc0cf81a10ebe031c4fc8ddf12d93b4e68182a5050134464568a3e9a070a241408b1904fa340c7698d110106061457a8c59183e3c5a80bcb9f0a113a3e38f854f0a96204c10187571d1d3c5e3c6881b0e3e19fc3e98d009a230a0413e8ed30f1a340c58c823107da2a7c24882ef0a8e13e428585111a56103c3ea84111e2e205c33f8c1b184a04ec6498ba717a632445988af90c3205f466c85dd00f23bac2638d109e2f1c7c0428819183630946498ba717a62c3c57c861d02fa153c2a58133025a001c5538c8315f62e3c0d7820303f6111423d42ef9ab6379417790169da7340c14086890cf2376e38f808514e9340e1408b1904620fb413e8a9f12b232fc492892719be1f5409d878d102e30945d38af920c205f4248806b1a052c666ed80f516320a5a6edc23107da2a7c14d810118d3234c3478bd59242256258cc28104620fb454f80f501f2234c49089590d1219e438f8085051229d63e9813b1ba50a0611883ed04fa2a7c58c88d3053a0a4c08082a1153e08c41f6829d04fa29d4248828105450bbe427833885030a0403580850d22340a140c4d11632234c3cc8ddd02760a0412682110426093c0d0819d033e05f45788aef1926327c5ad8bd315a2186430e85df17aa2564348854d05de41ac2bf8c6d16a2376c1c082a7057e0ce459982d919062a9c634800697ab2bc46498bd30c3a15245778c9f17b632fc492883b0fc63b4a140cb1d1642324c62c8af117aa05f430e8549050129d611883ed153e29d4151813b1bbb1a0c493895894eb29d458e8c9315e241841514b878a96187253aca9f04620fb414e827d09a22e1c78b8a751bb92d8e5d38b629e2f2e1c54f823107da0a7413e84d11632234c3cc824f034220e441d884d1bba249449387e31e2e3b4c5d38be09bbb37744ac80830d0627bc83cc37f20b33f345784ed391e2249c4a786511da615ec39e85ce9e2f09f414e84d1170e2d8c1bf4b87953e08c41f6829d04fa134458c88d30f32093410a82110426093c0d0819d033e0d0c5c38c6d16a2376c45588ad1e2e186275fc7e104e12e1e1f68aaf16ea2f9c00384070d4a00f40e0807305c210fc2368307170e0f5449289270a0a1f842c4827100a62cb462c8ad6970f13e469587e1132609c422a8b2b18f22e1a6edc799049a084c1088354963320dc419892111da1a344ac423184fa08c458c868d11a6337c42b8ebf05420a8c14e82930272134482c808302f62bc457a8aef1926316464f8b5b16162cb45c48b651bb5416624890589bb72a7c79e81c30a0211b416d845504e208041d989850f861c0c4788a571b8a376c2458d66a0b32a7c1fd895910de21cc4f48f9300553afe118829d01ea0a8a58cd0591632040475f505984620a8258cc23104fa2a7c75f8b1905460a4c83c8b350e7a163424883fb1b6a2564425860a8b1b2cd409c84d10f32020c0bd8af115ea2bbc6498c59193e) (ReplayFast.packedGroup 6 0xa5c07b8799060a151c27c8399010e06145788af515de324c62c8c9f163a2f4c60f8b650c3218744cc854b0a9e359c4cf84111b8a1c0c40987570f9e393c12480c7177e28fc4568aa887332a7c11883f7042e09f446a88c91072124c14f82a104660a3409c8e49052e03dc1828547162e26641cc8c2508162e9c57c817d00d60cfc43b8dc513d21cec4c14b178926359c4cf82c30a5731a46e24399827226642958c2508be120c7794217842e0a4410b83990545236630c861d0bbe17842a6854f1ce50e6610b823304620fdc54f839908d6124455a84970536412446488d51072215c72488d9195636c428387d5133224440a38c1b184a307c60c8c93174e316464f8bd316622f7c64e82710c9e194453381c3038207142ef899b18d631c46428c1718522aac5dc88311e323c242c948d98d261a14701871f0112051c3e9893f1a3230944068ba703822c3c78c82031566067c74e43998462412410b82331192235441c8e4907ee09f454f83050a8e0a6c27c83990aeb20e443789171b8a27a43648a9508161024295439990ae256434986850e3e0e640a387d3122224fc60d8c251832324c5d38c9f17a632445988c9d04de09c453381c5130a3b444f482391c6d085e10b82930462392454f83f7042e0a2407b88c911aa20e4824857508d6124455a8083092e14340c28af115ea2bcc6498c5918f22f4c60f8b470c3a2dc458b891f122e1f4446c4b17a09239245788c9317a6186457a8c59183e232446a883910ae256458b899f1d221f0c40188130e2a1c247644b71908e41da58bcaf518b2307c46488d51072215c724906f1f5a23622baca9f04620fdc8248217051208cc46488d51072392413e83050a8e15d458b8db08aeb085c28d82311c920a2407b82330fa215d446c4b1781ee19fc38f881b0aeb30945d38af90ae9171643c8338860b39c427189a71b8a27a43648982842f08cc11888c911aa20e442b8e4907ee09f454f8139042e124455a8083092e17141828cab1b62141c3f1891113de387c5788af515de324c62c8c9f157e2cb45b28bdb1ec609bc281900d0ca207040e280c70ebe177c1a98b5116aa31b460b8c2b155e2dd45da8b171062001c20385930432153415880ef1e350c1614e879901ee0c122e2c2170922020c1198231091604e446488d51072060c57a8c59183e26646b382a5123a17124ccc7d511b1171611888c907ee2a7c4ac90490466235441c85c50cfe1f4c46c45c58e3e2c9c78b8812842f08cc11888c911aa20e442b8e4907ee09f454f8217053a1e6407b8305195625644378dc513d21cd454a840b0812138c2958546860b04e43488683010a05f45788af5192631645e98b0b165a2ff430c861d1da2177c2a6854b038a1f7c386857d10623b546eb86eb185a24444cc8c4d18dd085e11981390462232446a8839153e412410b894f123e33b43e98e5c842f0a9411888c907ee2a7c4ac9049046604e446a883904fa13a42a384f9042e0c1433f87d30852267c6e28703102612e67d78c24885319fc3e990490272392448888d91836309460c8c93174e327c5e98b3115f2327430c85a902fa29943af8cd900f227e477543059192235441c8085073205f43ea8dd111b1085e54f823107ee13a42a384f91192256411988d51072392413e80e101e6039c10b867f085214546b3899f0a1e37144f485c50b9a10e443d8d6b06820dbc006830488531f4c09c891111b2309460f8c19174e316464f8b3117be32742d48271201a0a043af84031dd5085e07380f302722a7c38f808507321f546568c1b184a30646498ba7193e32445988b0f193a16a421482170806080c775841308323b821ccc99f1b8a27a425c86c90e8908ce11888c911aa20e472483f704fa2a7c48d8cbf04660a5c14f828d09260a843c880f70c1e142c2888d2b081e1f542088cc511b2306c6128c93174e2c745e98c9115f2186430e8549073204ec34b817d0e8601ac6e288750ba90e6607b867f010e15342a5854f02fa04cc09680071bd62a9c5578249190631b410a8c5f179225b42fb89f5145908ce54f823107ee232448d88d5197e20e4724827d07320a8c14d86930d0a0a440c690490e3e24fc60d8c251832324c5d38c9f163a2f4c5988b0f193a08cc55a853116330d5c1ec42338fa61c7c42b860f09f2142c2888d2b081e104466280891f2e03ac07e828104da08cc0fd460f8c1e151a1ccca9f04620fdc46488d5197e20e4724839905260a2428b80f70c1e151c2488ab501062b4c1ab887707b204ac0b5827f02fa3a4457a87d118b2307c46c460f871a39c418083d487332a7c11883f71192246c46a883910ae392413e8399053a377434888270f3203dc09d808502fa2bc457a8c9318b22f4c5858bfd1da207143ef870d0afa0804375846b130a37121ccc23111aa32fc46488391c9209f482482a5153e0fdc48d84e9163211ac2488ab50106142c569835707b20c0c43b812b20660e64005801102de19fc32b871f1d221f5440b8c1b184a307c6498ba718b230245878af91786080c100817d1c4607040e280e7000e2aac6428bb31a36183c7668d4a963313a454f83f71236151c27c850b0a2234ac20787d50822205c60d8c251832324c5d38c9f17a62cc45878af9193a3314041842902fa187409d8133025a19fc38f854f0a96001c1408aa703f6)) (q (ReplayFast.packedGroup 6 0x2abc55b8c6d182e321c61788311dce25742648a0b145918fe095813d10063a4443a86728163232446a8839060624741198a9107ee183c5da808301620a22181c23306060a4a1c7cf850992133c2034303842e344c3908e492092206c6108c2318fa307c62c8bdf1836324c5e982331192235441c885707ee2aa41818ced010a020c03c806d129e19fc80e87d112220a2409e864f01ee194466c85df0c3a001c5558ab7190a305c5d98c2f0b2620c44c4895d107e2742181c2170e423924824881b184a2e9c57c82330c7d02c610b87211c92412440d8c1b19262f4c07b8619184a2e9c57c817d018604ac30e85491842308c63e8b0f0466232446a88391a260fdc65f8517203a0f641ed847907320e2c1c7835906060804101800f008e066c0ce81a10076001c0588abb0ac22e945d84aa9842e1c8472490491036307c62c8bdf1836324c5e982331192235441c83f7129a254c554806b010a020c80e828901ee18742a485d30af616643e8813d12221942554c72110363094489cba715f218fe0c280f7051115d606e866c8733224469c42339192235441c88571c92344c1fb821704660e642ba879901ee18fc489460f9a56183a489caa919561a443418605027611e45de463f842e344c1198399155239242ba80f70f32232446a883910ae0fdc31f846b189204e4283891302fa36c46968af115ea2bbc3f189111926316464f8bd319462c2c5968bdb0c3218745338f251ec619442ee85491da207042e78aad0e061afc1014c499552246c6ee869102762ef60be8af115ea324c62c8bd316163c947684aa999da0214348463f8c7e141c09c82171a2639242ba80f70f320e6411988c911aa20e442b83f702fa2bc457a8c9318b22f4c6518b2d0c3218742ed8549122636c469687e312223d8c1378a650382083c4f988d90b9e26ec411881f0eed244e09c817d15e2324c5e9861d0d221a0c780854b12223b7231fc23307ee232446a8839197e183c27c82171a2639242ba80f70f320e6442b891b04fa3774348808308f204ec3f1872311363c040be8f6d177a3b5457885bd0c7e3aea2bac29d07330a941cc44d3810606121ccc4d308d6085c689904904660fdc390881b1842308c63e8c25174e2be45878b311836324c6488bd31192235441c88571c920e64655891d0aea186430e8913010a020c03c806d0cfe2ac466c8cf3176a001c3e985df0bba125c5578ab31dd631b46268501190e2ddc505840712c228b2489c20302fa008409684288aeb232446a8839073224741fb82331956134c23582171a264124390881b1842308c63e8c25174e2c3c5988c1b1926324442b8e4901e6039c2148085010601b40bc867f19e62ed400387d3092e143c5598575189a14045bb840712c228b44ea89f3130a39d2214c2011e4a080c0e181c1000e2a9c5558c83190a2bec635899d13aa25844af81ae8733134c10b8d1320920fdc390881b1832327c64e8c25174e2be45878b311836324c6488bd31192235441c8e490faa340c4a783990c32187448981390a0e10a2489c46b10ae0fdc5da808304023c94101817d0382008435f813b025a098c003867f155615346a58c851db2178c6248912873311ac5548399176a05e428385749a07134c23582171a26412411983f70e42206c6128ba715f22c3c60d8c931922392448d8ced02720e640be44d3854a134a634c0831c41134e10b83f71a26392446488d5107208cc82484d30e42206c6128ba715f213a42a384f918d234ac6b381391a0605f403580831a230b0c1a04d0382721c8440d8c25174e2be45988c1b192632442ba87d31c2a19fa2bac57504dd31a611983f709d2151c27c82171a26392446488d510724124269894f0e42206c6128ba715f22c3c5988c1b192632445e98c690c3a340c09c8429a04a10a2681c27d0a1614440418479081e05f41018411026604b401086bf1cad31a63ea8721155209f409c85750b512aa604184790731134e390881b184a2e9c57c8b311836324c6488bd3123632ac09c85070b521f5455442339192235441c8e491a260fdc10b8aa3152225344a990490e421f544cc8c1b184a307c6108c93174e31646118bd319222cc45878af917be2f0c63e823308d614cc63480f70c3218742ed854909a604e428385a902fa09c4109821500d602140e181c51e96174c51689d50af61664527865089a72ed404184d302f931a63ea872118d204e428385a90aea18640be80c70ebe020c03c8eeb092e33ca634c46b176a020c1cc861902fa176c269c12b0276134a5daccf305f22b4a1ccc2010406070c0e0839884671f5411981390a0e16a4554caa901ee15d2554c61d02fa152403580850106388443c85d28aeb09c40e081c301e6039c0038ab3189a2ddc6dd849b080e3bac4b08761145908ce390827d010615d407b861902fa176c095813b046619b22bac27d08f21c8404182010382070c10183990c3205f42ed812b027614dc269c3db10f219b21ccc0f301ce001c5538ab31906313457d8b9b16ee3e1420e81af09a6257c24e8a2c84fb0be480d42338af61664118c89b0b79085e54f827d04620fdc46488d5107208cc10b8493060a151c14682a109f215d44ac83990e8619fc6e287d3130a267c4888e2d13310e6654f823107ee085c13e88d5119220e4249829f054208cc14681391c92) (ReplayFast.packedGroup 6 0xb7c16d8e829bbf00240b74db18f1a34726d0c8f10e421f5453e8c25183e2e9c62c8af917be202465f8927109a04ec0be865100d602146c6c57b0ba534e63c6881a9a6334ac1ea4bad989a2eb2696c4d101ea34c4696808502f6387c5788af515e60d146498c5918f23ba45ad8ca317821e5c1c18ed9108e3b6a698d06115e22bbc6498c9f16b62d942818f3c9a5b03d42688507027234b4035817b15e22bd45778c9318b2327c5ad8ca3165a2d948338a6714ca09c41d98ee91312114c3a981c105e21e5c7884d2d8ba60cec7ba856905ad340e66f8231042e1c847f98a7d1a06256461280f5197e2e9c57c88089a07085c3908cdf11a608c453e8c25183e2e9c62c8b6f16622be45ef8959197e312448f43978cda0f6c1eb85fd072d33b609d81331f7e17da668c0070bca1a92655c837106623b2624c13b0faa141c48885a91012193c27e80b90ebe03c47754bbd8b32174c2eb86230aca2dce3348aff8dda1d1a55dc95f1e25232633686710c4617e42e784898dda201a1fbc2f919a90e5e285836c846302c414880b104620a7a088c111001d0c965f586a4846302c446488d51072215c7248d13042e12244a786950d261a1482487211036309460f8c21174e31646118b4d161e2f0c63e823108f2226c04483991c0616f42df89d913b6080c00d857b0b0226144b0887b05b20c941608b331672320c60b8aa715fe3c648294231842e344c05884890d2a1c84824881b184a2e9c5878b311836324c6488bd30d0a1f4c349894f0462232446a883910ae39241fb901d028e0e5c14d8195157611ac679849716e601d446c8f19156631345bb8bbd0a02101c2678961146d2ef6138826f038608e46dd4b738d2a1a143e9869320e208041018d1901d603f40e08f5295770d041ca82c31ace151a1cbc1470e42206c60c8c9f193a307c62c8bdf184a2e9c5988c1b19262fbc3e989110a0e193c3288a6714ca0e5c138826f0bc217742ef857d0b02114c4fc8d8d1a962b7c361905c891308c41fb84891955246e3f88670891302c410b83f71a26392446488d5107208c414d82a310ae25646d8891b11e2051c28383978f321f8c39088111836309460f8c1919262e9c62c8c9f17a632445988bdf193a09bc138864f0ca2299c10a81c3038207142ef8adf071e28dc5b98239190a23645d98592846302c414f8543042e0fdc6898e491192235441c80b115462a444a68953209208c43ea8721102a30846118c7d184a2e9c5878c1b192632446048bd310ae0a6c1cb847907321224035808900e601fc4cc85990ba6175c2a486c70c361d1c2ed86ed0cd1266630c85e10bbe39ca244cf25040608040d081c31e260e3c5168a3316ee132411a8c4d1e9630b43b185e310610e5e10b83f71192235441c80b11546254c8248a910faa1c8440a894d0536306464f8c9d203a141c244806b06820cfc1ca839707160b1417f8cd10332003c29b815101aa130448889f314c912261fb88c911aa20e44a6901d042e344c72480b115462a444a9904904621f543908815184a2e9c5878c1b1926324458e8489028604fc6988c1716f22662244ca9107ee232446a8839129a40742838aa320921f5410b8721102a30945d38b0f16622dbc60d8c931922215c6898dd704de09c41c78213042208540e081c516e62dd47a58c8518da28b459e8b5113ea0bc41a983aa8463150c3ea8721102a30846118c7d1832327c64e8c25174e2c3c60d8c931922215c14d823108f20e6424480731e322acc55b8c4d182e2ddc617838f1062262c28289f514c512267928203034208fc79142318faa1c8440a8c25174e2cc414d80e11836324c648901d0a0e1224035819906820cfc0958cd104e209bc24b81c3038a08c2244c5070faa1c8440a8c25174e2c3c60d8c93192212240a18f19156631345bb8999871e11c4307c1c3040112263908815184a2e9c5878b311836324c648880d04de375c0e282130463085411c8f4b146d02c611880b1051908c605888c911aa20e47248d1307ee085c1188a91123a0a5c150879901ee25641198c25174e2be40c0812b027234ac30783d906ae1222119c81710361f4c38e867e846302c415080b11c9226646128ba715f20a5c07b88091c9226640588c25174e2be4119829701ee232446a883907ee32fc1188959203a021c554cf710cfd0fce4af85608463235465f8e491332306c6498bd3209202c46128ba715f208cc14b80f70c32176c30e8c19193e327460f8c5917861f5410b8d13119220e442b83f702fa04ec099812d046219fc80e871d0a9e153444d80070b7a2aac55b8c85182e2ecc6178595106226244fa88a514bd08c611883f2846739244cc8c19193e327460f8c59178630945d38af91662306c6498bd30faa412410b8d130162232446a883910ae0fdc4a68953046603dc30c861d0a922aa4247901d0272141c2d4817d04e2084410a806b00320104003833f155e21e463685d3179223642a5854d0bee241c76c4aa98a92176c07b823100d6021c2e98f710b3108c60be812b027619b42bd85990e3a08c231fc48f067d08ce14b80b1846602c41494303935a39c2058ce4904660c0c548851b051203dc46488d51072247442b8d13042e4124390881b183630946498ba717a6324457c80b10c32176c31f817d19da021403c806d19b219fc00385df0bba))))) (q (q (q (ReplayFast.packedGroup 6 0x2c745e98c91183e187448b8a911f4a1e3c07c84d11e36093c51b881b0f9200844b087c0922f1f5468e44ef89de2a4468744ef85da0a8414b81bb0462085c27788ed81f21e3c3ea88171836324c5e986190c3a306464f8bf7184a2e9c57c8c91163a1344773824d049e28dc5198211042a1afc010896113ea33b476b8e4f0f8237ac0be81cf008a1baa176c2ed153634f467788ed0a0e08c409c82ed1a7a215c4688a9b037603e410b89591f1e23c448f88710fc63f84404829d15e22bd45778af31926316464f8c7917a62afc5968b6517b62f047b1826f07660ec432881c3038207141a4890500d6021404185d3067600e46a04905842203e44828bbf11b23b6c3ca8ed4920b39b42c98bb31772321460b8aab167e001c178819d0ab20aac01248ed85da13be69e8a9b17a90bb60dd894d05da343c4ac823101f2085c47884ef122e3fac41d8809053a2bc457a8af30f3213446498c5918f22c745ad8bd3188a2c2c5968b89178209341279067070618745158211042a067c0d0819d120a158404287231e163df2176c2ed03762534593829d0f3208c465580f912b222c449e88ed0b1a2cd441d884d109e2dcc0358e2d06812dce283813909a205ec5788c93163a2d6c126824f20ce0e0c10a819f0342067477482bf0fc23a7c59d42ed8376253410b8b27053a08c43cc80f912b237744788cbf02761f8c41d82ed010a3acc76a42ed8fc604ec65f88f109a203e4176808309a6382c7678af50bbe31645858c7b1d0d0bb665f884d107604ec47882ed02fa01ac69787291cad0bb63f1813b0f322bc457a8aef1926316464f8b1d17a632446518bfd17b630e4126824f0c3228dc3288213042a067c0d085df15be15ec71b8ed90b9e141438182ec964f08c40dd80f9042e36844ac494d846206ec10b8aa3152225346d885430a6e1c8453e8c1b19262d6c07c8c25174e2be42698b26969b2ddc5bc8c4d182e2acc5f58cd0964f1f5407c8f171e3601ac095834107b22aee15388c986860df22c2cb5b1616183c79e43979a5634c473a83db01ae074625e836c837706ec66f88d311ae08c44ac860b123a1f8c0e882971cb60a820e8c8d30376256448e89210a0e08c410b88d719be182c3f1813b10e221cc47888571a0634b414e41bb91a6215c4638cdf11ae08c410b8aa31522253429f85430a6e1f540dd829709a203d43c883970272141c72d85850b32232455d806b0ba63e2c2a48815186a306c6128c93174e2d6c6488b3103a23cf255dc5070272215c0bd8af115ea2bcc6498c5918f22d6c6488ca3165a2d1c79e8ef303a328dc519827103a22aea2c2c2310b0a085a464c59901560d047c582a71fa10e5e118821711ae234c66f88c715462a444a6853f0a8614dc0dd829701ea13443ea8e5b072e161638e8a7d1b5e3ae21cbc5991dba23220ddc7d5054a06ec09d8f49184a307c5d38c5916de2cc457c8bdf18923cfc81241bb854a1c843ea8857072e04e42838b270b322ef4464806b1d9601540b680d901aa002c05a80ad16e616141298b4d0a9215940cd81bb01e23a747b9817b0386071416c8af115ea2bbc6498c59193e2d6c55f8c91165a307c5b29067004a16a440a83ab05721d543c483731e263d2c5174b738c6a2dcc2e74b4d8a0e1c843ea858504a615940cd81bb08223dcc16c8e9d038607040e28007169a2acc40a8c4d18362ddc64984071922131c4fc83451b7638a274ec1fb17d340741384b4d8f121df43ea8507120e1c845f486a508e22fac60b8c2f16f220c4203895d098e27e41a28a2f07562b3c64d43978e421f5474e80851e92309460f8ba718b22d345e1902508f2226c79f83270b7a04ac16c857b072d409617c8339067e00ac1648f429d3b1c843ea88570b322ef4464806b1d9604ac0b48163001e24640088569005211e42e78b730b0a094c2ed85f9041e08bc25d9025092e0f5416c8e9d20c22bc457a8af31926316463c8ae119222c2c5968c1f18f62d1c6eb8203102a0e6418f86bb0efa2fa47898f4b01960dcc5174e9d81ca3a725b9c7b30c4e2dca74ec47902c605a40078569002204ac390858504a617e4107822f0976125c1ea82d9204a2fa440a8c25101a2e9c0e181c1169a001c18f8ab305523a725f4c77d0f122fa2812c1c51e4a09ac80ecb0918f22caa5f4c6a517ca2fa46428c4d17662acc2c780070382014c1008ad1193e2c127f9c13b0fa63e127f5c13b0fa63c6a7f0c5070fc603e409d81811a3a2bd457787870f1e316464f8ca3165a2d945ed8a670b5213f4327898920b93f165488cee9cb703d43c88e5b1ee1168643c85a107b63efe1ea80d702dd3eb624780ab05f20cfa5e3cc83178d3ea638e881a9f2f021c07c871d030a374453e4f858e3a374a7c1c163001d3d4e04982f7067d3c8e67c8597136d36c65518a9b0faa36c278dc78d1e3312e440b4f178faa3c463c68d00986b25741568891070621245ae8c7918693bce156889106fa0c8c16c839f10f626145334907869227d44838a651f520ec2770c5d30bfa0dc276ec16902c6003c1b88ed38ad2174a766c479064d28ae1a485df06fe186451588ae9d0f11e4792857b107621342e78703040207047e28e6d9062164c7438c289caf32fc490884d109e174c19d82f70b5938de42e8e149c5b174c19d847d0b360c2270ac831113a309c6418c409c07) (q (ReplayFast.packedGroup 6 0x215c4a7812508f2226c7928201064e1a940e181c11e1e0bca10cc2ed071e08c410b84fd04321a54349868505361c843c8890509a2040449e8c1b183e324c62c8b1d17a632445e1824d049e18645198213042208540ce85df122d086610b8231071e13f407c8219053a1a4434187991221086610b8231071e13f407c82ed12a6253c39082a50f1a241460d8c2519262e9c5e98c9116622c3c57c861d0c3220242698d2b121a19fc5588cd90fa617740be807900da001c5558aaf190a31b45cf8b130432125c67982ef0a8d086677582190a12070c135490d81f2134c40480850a9e05f40958133025a0f6c0038de5154e2acc6ad8c83189a151c57d8b7708d624341018a3712c2414a490c1cf04e1245e5058c8718da30ac5578ef892231c8c042813b1e0205f45788af515e6324c62c8c7917a62c2c5e086191e161814485c4791891126e137849b20c924163c6823289fb13f434442ed871e253c118821705da234446b8d3d120a0a7c14b82a101f21e3c3ea8917102e306c6128c1919262e9c64f8b1d17a62be464e861d0c322aa47cb854b0a9e123c17c902500560cfc27c841100d6027c0be80b5026637ac1248215177e33b44c488a514cd24161768d3d10ae235c1c78231042e241434a86930d0a0a6c39087d502021e3c40c8c1b1832324c64f8bd317ee2482482c2ed1a7a215c46288d711a20e3c4a78231042e03e451582a50d221a0c391808502761f8c0be8af115ea2bbc5798c9318b2327c63c8bd3157e2c2c5968b6517b62f046eb890b164e141c4888e1f1ec609bc1d98651069207040e28904921703e4042813b02fa2bd462c8b0b15e2324c5e987e30e4611e41018f2503423b443c1890a964f021417c8b27067e3dd419d853118820b5c1ed80b51bbd2c9e0bb825507ed28ae17688d7046203e469e838f129e085c14e88ed183630946498ba717a62be440484d305f204943bc87b50f4a187430c86ad0a92176c51580850d2e05f42d1812b1e7219ca515c67f0b3a04ec43d817d0de201ac2ea41259a7a0be446288d7046204941eb83f701a2404248bc78f122d248e16b833a92433b444c481c50afa1baa485c0850e4611e444d8eb091db1c8453e42ed871e08c410b82ed053e0a5c15088ed0faa396c33c468f867e01ac0be42ed842e08c434784fd12421a54342829b0faa1e345ea810109a2306c60f8c1905da324c62c8c9f130e15fc4858b1d17be32743288a6704ba0932490c21704621a3c27e8723010a03e449082a50f3213443418821104e209409d87e302fa2bc457a8c9318b22c745e98c9116162cb4127824d0c3a18645198dd70336083c76385db13e63d343bb86db0d59248607c80850e460a74656878d183630946498ba717a632445878af90c3a18640be854f026604b40038aa71566320c6268afb16ee243451989f713ea33b2486c4c7099a414c203847104051a3e34486910d2619fc15287d50f1a03e409d8bd5183630946498ba717a632445988af90c3a18640be85dd0bc201e40368007154e2acc6418c4d17522ddc3478ee707e628da347c4c7099a3bac282840689fb1a343478679010a3fca1c7c4fd15223e9427e8a91071e08c40dd829b02020a8c3c7829f042e1c84268890d127a3ea460d8c1f1926316458e8bd319222f0c127824d0c3228cc0ce8213042208544548a0b190e32246368c4d18562abc5e58831000e3bdc2fb490d89a204043c7872112461f4c40a8c1b19262c745e98c91049e093430c861d1dce28cc0d0819d042608542ef8561141632045d447bd8cd229e479144fd871e08c40dd829b02020a8c3c7829f042e1c843ea88151836324c5e987bd121a34f427e89211f7a33ba27ec90d1a7a1e3c39087d5102a30945d38b0f16de040427e892192b234f43ea88f1123e41cc49044fd80d602a4048809d08f2003c4ac80b511e2247c4908b4d028e13f2486c78f0e421f5440a8c21184631f460d8c93163a04042688a2b05da24341278d2d130e3684593888303e627626d0c9591a5e32fc493884d1cae350637785d28f7b06ec151838f05361e3c10b829f0e421f5440a8c1b19262d6c11881011536150c2688a2b0f7a34b63c78a2b00d62c9c0544d0f89ce13742074d038fee1ab2677c95910e2174a564c07f05563ada49ec54d15923b9a486c507102a0bb460c8987121a327c49e4cd1833a093a624c2031e4a06847644c4188d633cc24b8b4c987316042de4c358c3a30b677f85be97ab1f4c7a44b739e662d361008203038607040cf819d19f52c9e3cc87230faa0bb440a89871106306c60f8c21192631646118b1d19222f0c63e824d164e16f4109821508e2160c7a84b3f9d6a186259acb4d080d2c9e5198a3713ee27d456f89d918fe2e9c5878f250402070c7a64a2b88f21c843ea82ed102a261c4428c76871f06ec1c7829e929b262c4ec493d993a299a1c7c8d3071e3f1244ec63d0c750e3e0dd821711ae234c42b838f0462134417682a28b6718e42e944ef812202742e5800f021218ea1c7c1bb05350bb639087d50f22205460d8c25183230846498ba7193e308c6488b0f171a2fdc63e8a37146625744af89f713ea3c4c76b8831038a309c61686eb190631346208b77071e11c42828f2513b2115418a85b3113906ee1188217037603e4176829705421e3c277813910122bc457a8c9318b2) (ReplayFast.packedGroup 6 0x1e441c1824f049a0aac21082150f81167623a831708de101c2638ce68b1b1c1c3898fc31f161a942b2859d0e9a1ab22c2c5650d5913f63118ee0893708cc118812507fa03d414b4233824a0ff41f6813912ae25541fd89510462085c04184790466126c46b8d3d01f241845788af5192631645ad8b0b1e4a0a7444784fd0402080c5a681c30382067c0d0819d068e2cd456644fd88f2020c09c80f920c22bd462c8b0b1e4a2bcc63c8b47165a2bc46498bd316b6215c38187230e3613f483a85990b9e175c2a4802d015a186c02a8fb089fb223c3bc878310521a943e18beb182e2de427e85011e7a132c20344fd84de09c411e81c31e79135e5088efc893708cc09283fd042e0fec23c808307da04e4118849b01f241845788af515e6324c62c8c79163a2d6c5e98b0b168e3c9414e84d10f3216341bf8383049e0d1c15581a120ea221455c449b846604941fe821707f611e404183ed027208c44698857093641845788af515e6324c62c8c7916b62c2c5c48b47053a134479e81c30a020b6c10083271386115224dc0f505390bb64d68e74846704941fe821707f611e404183ed0272255c4a882310e4208cc46b8d3d01f2215c8308af115ea2bcc6498c5918f22d6c5e98b0b183e2d1c79282010406070c0e08f3d083a0bb43c7888f0342067459a861885db080c42b820103863cf420e82ed0c3a18645b886bf1d1e3b2423fc599201d0bb620e877b0f0e1a945f38be318da320c5ce8afb09ae06bc1a282ab06f908ce10b8721024a0ff41fd847901060fb409c823105da08cc07a84d120c216345788af511a6324c62c88570b0908ce10b812507f60ff41f681390e4208c468588d308fe08cc65b90608467342c07880e504650bb63e98f3e8467234c42b872108f2020c09c82331bfa0bb223fc8570e4211e404181390f121df423f906115e22bd46498c5916b62c2c8338f2504021a940e18beb1d463cf223fc77d0f121c8423c8083027203c4072838f072f2c2463c8af303050e3e7928f0304010bb65858c7b085108ce390905a843301540b6800b015904961188217071e049414f8297054203d410c88d70f1e0bb4119880885db086469e812505420a5c46b878f118a08c414f80f505da0e3c4a9894f042e34ac1cb847f0d2e2aa4119caf518b2307c119447f8f8619fc32b871d07b6204c17c8c25010e2e9c57c852e843308c4092829f052e03d415082ed071e254c4a7821709a21e441198c1b184a324c5d38c9115f228cc40489f31a5639d476186f7043232ac4db847f162108661188125053e0a5c07a838f1ee219e2092c38f0462085c10c88d71a7a215c09286950d261a1414d87210f1e1f4c080893f1836309460f8c1919262e9c62c8c9f17a62c3c5e18bf711b23b440e0858100ea3c942de89c50dd5049610c8d3d10ae231446b82ed071e254c4a78231042e03e4092829d0d221a0c41088250e46021409d817d15e22bd46498c5916b62f4c5858b2d18f60e5c24d86051e02242c30c449b8e46215c3c1879511a23b0c748849b142226b423c840f082213f2468c88f09f2359c20884fd08e2101c5bc8c1717d62bdc352488f898a417a27ecf250402080c35281c304862fac1bf8c17068a3fe224dc7231d86290427e43979a563b0c7488a1110ee34c4177c3db01ae0db2092c21911ae08c407c82ed071e254c4a782170e420a9417783970cfe1f4c4098c25174e2be440484d302490e5e17782170e42086446b823101f234f442b80851e020e5c09c880915e22bd45778c9318b2327c5ad8bd3183e2d9430e86191026152c2a787c90f9e1a945f58c17185e2ce441883490bce22941bf837d1a960ebc20d82dd057d0e5e04282ef04320a9427682170e42235c11880f905da0e3c4a9894f1a56151c235812509a6226c5788af515e630d46498c5918f22f4c5858c1f168e1864747834d85520ca2092cd3d118a08c409282f90f6a1e941cb89ab0d590bbe10c82a509da085c39088d7046203e469e885711a20bb41c78953129e1de43bd878705de04ec3e9818115e22bd45778c9318b2327c5ad8b0b165a307c5b2834d111e020c23c90651bae13ec24d8f3c911f1f4c42b888f09f2359c482827108221a940e08be517d6321460b8b3d16f2070c1788407068a0eaa447c54719e6121c5088efd1d8639d44c089ab0d5220121a6c21911ae08c407c838f05de04ec0c08af318f22d1c57a8c59183e2cb45858af119262d6c3e987870ef61de415282170e4234f442b894f024a020c23c90651bae3c94100820308061a940e08be517c632146418b3d15f60bcc71981ae85df086446b87870ef60a9410b8721046203e469e885705da0e3c4a9894f0cfe02142978af115ea2bbc5798c9318b2327c63c8b5b16162cb463d8b65168e2f041778139069a11e444d83290552223a1a6c7870ef61de4276872109fa13e46b38411111e11c448286a517ca2fac6428c17167a2ecc5bc890d05e2346c20383ab069a352a486c001000a07040fd8dff04d124160e287cf04e1223e792820104061a940e08be517c632146418bb315f6414c68d44fd8a8e11ac6798f250402080c24b8a110d4a070c77e8e7517d6256c4c28c1713ae30bc5bc888f1062101c1a4841d06fd0bbe118821911ae0e3c042852f15e631e45a38af518b22c2c3c3877b0ef20a9410b87211a7a))) (q (q (ReplayFast.packedGroup 6 0x2725d5cbaf17552ee62498a8f1d22151c5dbc97f1ce12ed60b483db00ce19c25d7c79101ea13440c28af11b9e3d5c6c28c1f18b628dc40d89c912952eae3c880f509a206145788dcf1eae33a46c28c1f18b6093c51b881b0d6a10943d84ba7859625e421e4ba58e6e381a5cfc721112e11e44a58c5d18b63ccc7788d9d0402060c1328818956f14dc55b4a7b950a29ea2d0c8710b410c16419830487930f841e44aaf8cea2aba1dfc3cd077d26be54989ae895b2a342564955820e2552486c3e512192ba65d28ae896772e9459d4b57974a2d5a192cc1706492e7660b8c149733305c6024b97982e2f325cacc1717712e4e60b8bae9607305c5814b8d989a2f2a5c5cc4d176d2cde6268b3696a731345a94b8998da3ab257ccc6d15f1101e63684068a3331b428c4b8598da318a5c1cc6d17552dde6428b7695ef321457b4007990a001a5c0cc8518c12dd66418b7488ab2e9c22a4427974e109a065cba70195014e5d38052964b2e9c592476398461d8a375cc230dd52c5e6118b169597308c5654ab998462ae25bfcc2317ad2c8e6118b2296fb31645be4ad198b22b42563cc59158d2aae62c8aaa96f331e45bc4b3198f22cc2584cc7916112b4e63c8ad2958731e4561417398f205ca457cc93115d2dbe6498b6e8d87324c36144ab992612aa56bcc9315ad2b366498acc804b324c0124b5b993e2d6a593cc9f164d2b8e64f8ae2957f327c55f48af988a22ba5becc47115d21b661f886c96f330ec4364849986e2122418cc3110612dde614883096eb309c4184763981a1d8a5b7cc090ec52d96605876296b7301c3b146eb97fe1baa5a3cbfd0dd52cd660086ea96632fec3754b2797ee1baa58ecbf90dd51b0e5f786c2962f2fd43614b0f97e61b0a584cbf10d851a965f686a495f32f9c3524af797ca1a92255cb9509552bd65cc84aa95cb2e5c2554ae3972612aa22acb8d08a92b865c5845495b72e2422a4ad9970a1152213cb83084d2b5e5be842695ab2e042134ad396fe109a203cb75080d032e57280ca95a32b8c0654acd95c2032a029cadb00a52b2e56c8052958f2b5c0294ac395aa014a55fcad100a5009655f802495732b2c0124aab958e00920b9cac30049001e555800682e305cc0068170956f0fbc58b4a7b99c632c225ac4b514f52ace419902495631f4c72d45a18b421662182c30509d50f2645e83c890cb2a144324aaf82ce3fea513c6ab144d0efe1df901495532a147ff49af881226ba553c38520892a1e5428d5494972a146af4a41950a292a51fc2fd204122e635588b8895b1aac2564a2b87be40624d6ca851aad255e5428d5092ab0f9c79344ef8b9a13ba4a9c3e51f5925460618cec929f0f7c5da493f87be331249ec757147d120e0438482922f19d470249119f2640b2486c40d20511f0639087c0921713ec6a149078d12256246cc3e115a523465438d58918f0f8c7b044f1891a13c2462ca8d1ac91b5601b86d491231bfc6f948858a2e0f6223fc12508fe0a423dec7c30fa23b7a34bc12505111a561b88d348cf304347db447f88fe19e2349c7b30f461ab2348c5a70cd91a1628b816b07b513f62cc84fd0cda18ec0b081670d0715a40074679824a0a32306c161001d1816315866c88ff11fc10b872111ae04940c28af518b2307c40d859d8f220a222c6c62b0cdd126e2fe866c88ff08c4092823381ea0a22092c233024a0a821f6c66f0cd201842d54125824a0ff4118849b01f208cc1f6813912ae0fec4a8821710122bc457a8aef15e6324c62c8c9f18f22d6c5e98c33183e2f6c5a3858d00d6021c3028d3d10ae11fc3e9859d0e061c1c3898fc31f16183476485490af6224415688490ca20df44e6839f064118163c6881b0c3a15247e1458d846204941fe849b01f20fb44048af518b2307c119895707f6085c2c687d31fd634f442b86050b3b167440946058fa603e44048aef193e2f6c5788c9317a604e4381871d0e0e1c4c30686051a39183630b864b0a9215ec2e7460595e631e45a38af1192630cc3068ec911220ab442489cd06511636118812507fa126c07c83ed10122bcc63c8bc115ea316460f8af119262f4c119895712aa0fec4a882170b1a34f4302847f113616f42bd859d201d11fe302859d08fd1816381871d0b32173c2a4861d0b3b1e3c14b458d81f220245798c79168e2bd462c8c1f15e2324c6488bd316b632ac3c690671e2e340440d8fa90c321f0c3e487cf0bb61ef44f98a2d139a27247a582db064d126e11982a1118e234c46b8233024a0ff41f6813912ae0fec4a88231042e126c302806b010e16743e9880915ea2bbc62c8c9f183e2f6c40c88170e063e2c2c6877d1a6a15ec5f380b50ca2192c63689090caf2f242fa459d80de01ec043806b10ae04e42cc8f8b09fa175c33487390e5e1f0c35687f70a0e241c32b8815183630946108c93174e308c5ad8b3118fa16a433c800715662adc6268c1716ee30bc2ce8399106119e610882968caf1e4414b4605893604941fe83ed042e235c469885707f608c4302813902f62bd462c8c7b183e206c53e8dd30f121df43e786a517ca2fac6428c1718d630bc5bc8657069220c44ae8891198d195e5788c9316b6419c5778c9f16ca0dfc26684070a020b6c1d54605893604941fe83ed027205ec5788c9316b62c7446b823307f608c410b829709a2) (ReplayFast.packedGroup 6 0x42165cb85f4a107159c2e741c79d16071c7295081945e26f452f5049801e027c16683409f1f0cec1a0845906113e0e5c985629df327d45194eb180d60cea724cef905e138de2b286230cd232f63f68cbc8d1b173c31d84fd8bf226ea1cec39d063d06ee27e868d1d6206ec1494c1381060a82548c91d182601bc03d8e8a923b0394098818089fb13f47c78a911239304e0c2818301ca03c409b8e8a977b05ac7ee4907825604e47ee41c99b7a072429148d78fce234e57c8c1289fb235c27e8e4880bf0f6402f83d48f83002c00680ac8d1305a47c144fd9f1e41244838a9f1f1e1a247588bbd09fa1f447588f8f01ea1e4426888171836309460c8c1d19d236147788a7f049e3b9c469847f1d1e28cc7198a3710ae00544fc89f512c22b7c7898b751d5e1f0457d8e9b035a11c40e584d317be38dc593507f9636383c135507d9dae274a83dc7c30faa05ac3375049a092392231fc0ab0c7d41de2838a66a0eb3abc7898e9b1316298a839c329064e0ab47b35071965e3292837c9611d0541966f88afb0359417e3898f2aa0bb0e7c191505b85560aa467d5049a092085a825c0f50f220dfc1c1824f146e0d2421188450d8238e2824ceb111ae13f409e87d11e323e3c3448eb1177b06ec14444fd91a63e3c3448eb1123e166423f81bb00d62ef42e986390c6a13f2822c3b316d62cb278cc0f51e312df65be8c969e331e4478c502f8ffe22ea816cea31d6a33f2814c721197540962fe8918a04312442a3501f8a3a0bd280ec0ef19fd4066095813b110940564c289e8a023363c6bb4dff88e637fa7ffc51d02be0f627fdcce313d13e764198dc51f3a36d27f9c7c7102d3d8640c8f6110353fc6105833e9f3b214c4bf8f9c9fcb24444f44fe186b2027a293c01d020914862908527081d2b9e05e810595ce04127e8c329209a2bca7e7c2c506813f1635786ac9d133a2474981829f1f04947c74fbd92c23ef225cc7d3027612e440c4fbd88ea276a7dbc573001d3ec63fc87ff0d593eb603580850c7d3e964b089f913ea3a0a7cbc4a104353e3e758847f010a0a327becfcf10353dce3c4877d0d493d863c4877d0f9a1a927a8c84318453ce673d85bc9e4f158c791cbad1e553c5e17b816507b53c3e0728cfe9e073a6c59b82be9e0341e40c04eff800e148c5d98ba90b2a20ac4c38c2313a13be60038b3c9def0e644ed8ef39a122e4c6114eeb86ae1302770c57d1d013b7e3b288069dbb04ac0c04edb8f121f3c1924ed58bfa19ba763c6a70b59337e5328cdf14cd3ae63e888189d6b03ec6684eb389760db2758c12505213ab63bf8ff09d4706843c5824e98071dfc192472798061c9a74fc77d1fc93a764fc8a6299bf3b5c65fc8ab06fd241e4838cdf197d3a56108826e9d1f1e147f24e8783421e5c1274e5b93b62b7c4ec4e57833a02041014e43868e03a41bf4e3392be1e5c51b4e2d92de158c5c98c669c5308446a64e0588ee37fe0cf82029bfb1aa44034df39bca0cda0bac009001605d26efcde90f121df4795491d920e247446949239eea248a348c62b0226316461986909bbb2e546384dbb8e42029c7e14db1914628ca6d7c7ef1b431fac3564d65810e40126afcb9716a935662858e789aaf3a2c5e785f48b172e242c585189aab34ac69d83d89aa325fc6e24d439a5634ec1ed4d2d8aca26ec35687ef10513476042872319b1342e44b8e3c99df017c02e846899db343c4bf8a891b89339e02c901e99b322542df4ccf810a175a5fec05517f933161e983d910e624da658c06b0122023c38f8e9491870f6406e83d9118618243b9876d1d8532b644a8085200932ae2cb88bb0dda174264fcb6d075d327647e88f71a11324e5448d2b19233794642cd0f0a8d320e3c5877f0d4931ee44a8c6098f3276c4e88471205d31b6041860111d9318e004800d024131868008f4898b3044c084800e989b05a417b83da9897251479e8c4996c63172614c4dd156a139c6b388650e6230a2623cd33188a39d44ee89e8988b24bc494883898830c94638899a987f0df41bd80e9098a33ea61dc815184a3a3461bc26f04e2084410981c319f530ce0ab8151001d30c68008816985f33fc7458d0913fe1a92615c9151712312a614c4dd09ce103c4bf84931532219439d8d031d212e7e0418b9e984f1f5440b4c238d7a158a610ca99092234fa60bcf5718b6252a39cc6750cd219c42fe89190e71305654c8d2b10ca151a606c9a10ffa33e2605c88b10fe3aba604c8f7128d301e2488a991b8a3ff46da8c0112e2119443b83091f36002416b8340980b06140c180e501e204cc6f44c01922236d25ffc7e90bf238d23ddc6c50f761aac3a24bfd805a003a5fdc09d001d2fe638f8e4297ef25245facf5903052fce39e8aa110512fc63108ccc97df03bc0ce817b0962093a5f6c1a10e36257c3618b0703f52fae00788390de621cc0344be7912a22645f2c49106812bd627f8af497c739945504af5842613244fc8af497bf1c3c5edc98913b10ace1928f2b1a120acc6f44bd78bf2189439785d0823b043c08e800e979b00e482547398cba197c5e68ccf0ba51cbe39c872f0d592f3602f859b179a2f4e2b385d2979b17e42fd88390bae174c43d85650de21ab25e5c5650e7217425e1c7910e3e206c60d8c1f19d236146d2824f146e067c5e0c6c10f612ebe654800f1132)) (q (ReplayFast.packedGroup 6 0x166c007514391e60df41bf883108362cec15f50fda136103428b829304420a44017828901ea0a342608cc3142228548a18885198a23c41e9892d195a0bdc8a4800f129215b462d8d9d21f9452644a88f105f20bdc41c800f0ada360c87ec7211e92206c3e1878f050a19d487e81e0a28f23c48a2cf5718b6251a8a1c12b02d606043e88dcf227f307c7a4509b852200bc14480f5227e330c679909b112a3d7c48c833f1bca0bdc20782c9001d426e28b8291052600bc14480f5227e330c679854715120a348a08de505ee103c00782c9213605ac44288f119ea01ac802514187a60f5409588f11eb9330e14685171986225c4788f1705b20f5289fc159005d088601782750442221489ec8b708b1426e3e888ff2135088628b8293044244cc148802f051203d414688f1198633cc2a38a8919ea01ac0c290291b9e1e3c60f8f490fa2387646e892c8c5f01b403c8cfe844309d4148802f051203d41468517081a12ec1108223097e0f4c44288f10c5e151c54c8cad1986246467a462f90e623c4148802f051a0a4c2a1862f09221c848988efd11623872898c7791c8918be23588f105b20a2407a828d0106330c269900915e60164033904d064e226466085d70baa22c442688e90c5d44ae0418721030a08046cc8af29da3020c766c7210c013ace4788d8288b3036c7594159916e0db2017c291005e0f8428b81591da20f4c442887311e20b6422c8a99112e252462e8d95051a020c766445985b213ac2a3828908b20c1c004800d2256102c898812311c544ee82682a7063d44c66b588df05a944ae275840f225610ac0708d6a9da300bc0ac83e109d6145c1ab9133112e0a34768883305220a24149913b07b644c46a1513b85b23c5c89cc0f711c544de62a894aa26323c449987d118c13b461ad8ed0a25744cc14688971e2f11e4041912b064d330e14682910106225c8028290805f05641f08517005e330c1ac800f07923c5a818c22d0509330e1f0851707a6221417c9030805f0f841628cc3004e44d40178885206322c4768c8df107100be28b82c51986009c7688de5226a00bc275835706b60f1c207883912fa44c2768c3e11c2340c41e94cc387c213ac6b588df119a0d5c41c8cf3198505661f0812b02d605940af8159001e384416288df11c6233441c885705f244d448c8289051a0a4c07b878f1d6205f45788dcf1a46307c768871f0f96204a89ac2f907c20cea7afc8951ebd426e63d8f5e9c2305640b5812b07c213ac28b91372266384444b88f111fe2a24146913508f209fc1498af31d221c8484d513782b205ac09584eb0a2e0d5c144828d052609d4041913509822bbc6e78f5713e628447268d8f183e316c47f87d10ca2205c68589491ba6299452f885d0efe1e2c384844d188138468998e1118ba3bc414691358106060a899cab51532151a898d01f19e639fa897cc1709a544b6095893507b544ae5a58f57030944a62bc80090b59449e3b38606a24b1f1c3e68324a2473e6c19c4fd180f60aac7e8817ea24301bc67f511f9a462e4c2b0861ca23b34245c98560a0cf419c74d445585b6115288dc59b012e175a88cc6c50e8d445e39e8ce10fd620a288ac28104e11cd641490c10cdd15de41487351a8e17e42bb863aa227351c4144cd181de33422bbc5770cde0024005816ca22303a4108824c8e171c5c385910fa21a3caa884c24f221228da37fc6ff050918360b3860c837706ec85a510d8f0a439e3ed90e6a2170c9c19482df055a34226eec5951bba2672884c6c1084a393a883cf2f1ff2154c1925105833a37a2881c99f107144063e2877f102543fe1a383aaa1871cc486150fd8dfa1bcc2e7447f8eda11fa053c0a70e8617626a0cd410bb143ee0718e8b1906205c40d87c50e261a9287cccc113cd43de2b285d888ff1dcc67c43fd81061c846ea41bb83760ff41fd847f024a020c14650f59d861bdc73a50f385b60c82878c9a30d5943be0c280f119fd10be6e289e7085e260a876c071026a060a7c5cfa71f152fee0488bfa834b07547728b01034a001a7e9cb971a1116962d286ad0ae215bc7e9800ea1d705a40074f399e72307a874c59f0122175a873c9f7042a2dba872c7d502723972871c72106e23e2a24dc16309353ede17e89b110f516962d185a51f6e20e2870c721014e3e2a86fc599107143764fc89f716f5436e4fb8a62a1b30ca419390d785ba416a86ac72f0d29434e4b986aca1a315f438685bca19f084c27d826ea19b18f440e90cb93423a42864c4d1211e3c7c74050c7936a27a2862c63d1046430e4d08dc4a18317e46a350bf8422355a85ec565130542ee03e8cfea173257451750b78fde1fac4dd8fe8a16b049414950b3855211d419450b1826a04bc6f450af998234d27bec7031ef91cee39d86aca15b26844bf86ad09ca103a855c2ff133e0cf402d887aa15328743b7840f214f25fc74850a59d861fec3564c3784e2070461b50a3840207ec20b819d1ca63fe4352858919fd4286066816ca13f2004356509d8a6a0a12487c90f05be193c1d780c90be9426e4c28a7f13b1426601380ac97b73c7c0968cfc8e171c2c5ed471792be1c5c4ed509788ca0c1a844d0891ff142566c78a5ea12701f46f450918f9a3caa847c34906fd423641d88388c03180440c508b855a0e0a844c34719fd421e6f882e10a45) (ReplayFast.packedGroup 6 0x8b61a1829303c213b401780f503ae1aa435584dd09860ee41469079030a01ac3a384d3156a0cfa0ebc29303c213b42738d0f098600bc28b822d08b6075c2318467052203d414183e504f20f4c6868b611eae38840c2428381ea06fc38183bb0106134c5788af31eae3f346cc8c5b040211e466082851aa6343414183dc850b2264728422d85220a4c0f084ed1a1e137401785170a7a14ec146822d04fe1bb41428de508d20f4c1ed886f117a29cc1b689b319ea002c00680af19810a163e180f50e063b42116c28d03c214ec29e829309da00bc07a8d0f09ba145c7728285045a036c1e98de508ca0eec66183f69dcb1c0c095816b02be3b946f284690de23dec660897f010a1f446e94f7b8e92246419f4ee581ea0eec772897f12cf225c4b34ee588d20f447484ed1810618026e6c97313d5353e44c894483c3078414942339d92193a110c15f001d0786017822107ca0fac0f082330519336e7ab8c5b0fe9300e60b8184967f04ac0b588ff1eb908ce44b823312cf11e4390808309a63c5c8148ed122562bcc372874f089e01347728d990d76080a448c2031c7e2c2a0f0c1e104420f941f5828d005e0a2414983bb81ea020c2698dcf1eae307c62d83bd0b4e1fd44488d09224a0eea448c8f9110240123fac88d1295169e4798946877b1e2c38a881a877703d42698dcf183e020c30088170e121c5460143b788ca21dc37b89b483c308840f083bd07760f941f5851715320a34041802f0b4e3b0c73a90f50fea1fec401846510ee1ab41db83070ef21ed43d086c50d9a00f4033805901ea3dec34c8af115e617446918e6b1132434459f45a7953228445078ab50512169c4008a6d0d5a25cc4f445a79d22119443b8307001a018c81843f793d23a444b88d3a876f290477e880121a507860f0822107ca0fac146802f046609ee2698f5718b635ba139c8f31289078654c822107d60f94017851703c22ad4144828d052603d42698dcf1eae307c62d83f7076e37144f48703198225d4207846904f609cc6bf914b10361de43c784bf8bf21dda1dbc3f71532145c0f08ab5051a00bc11083e507d60a2407a829309a63d5c62d8af11a461ef41db84bf07ba44f437f86ad0b4e1fe48a587fa8b4f3b0c8a585a6897f0a34017822107ca0fac8a1828887ef2a6428b81e1156a0a34017822107ca0fac14480f50526134c7ab8c5b1b9e307c5788d2301061ef41db84bf07ee3ec473483dd0b4e230422c44bf81ea37144f48703198225c45078773103618043c787d10cea24b483d41e1876e2a641108517081a07845088a17097a12fc66083dd10f6259c37fc6f70dfd21ee3568d4f228d07860f083b7153208841f583e5005e145c2a08289051a0a4c07a84d315e23d5c6918c5b0f7a21ec734914b21ea429243dc0f51f6239a41ee84bb0b4d1ef639b89731b69169e14288910b36015c3398aaf0bb6336a0f0c40d076e2a6411083eb07ca00bc28b91470f7a1504144828d052627a46e280f5010625c43818cc10e5a180411187c30fa2130484e892d06c6078441c85a710f51ef66ae83c18ff6427a1dbc3c104ea0eda1e0c22107d605ac1e0812b15320f940178517156a0a24146829304fe03d47bd80831eae316c3de83f7229d1ef66e287bd0e06374a1fbc9f3051a0a2407a8f7b15de363c1498a99130a0fdc50788ff0fa2297a1fbcab519820fdc8568db4876f08841f5816b076e2a640178517098227cc5088a1719820fde47f854105120a341498dc501ea3dec3e88985212a2bba110c02f0a2e0a44144828d01ea08841fb8a99226640842698f5718b637340b5816504fe09e48a884c1142223fc4a488991ffe409a8a8c4bd0796453e8a58ec2a04f13041ea8a11142a285c49b8cc110de21c438091470d593ffe20683c5060e130443b8879142e451c66090269b9b145c1fb9133153240847ff828d005e0a4414480f50526134c7ab8c5b1b9e307c579904d15e2348c2a3846b010610341109143110a0f6c1b184bd05b20c9c18f8899111a22041558dcd1cea3b0c4f0899f10063bf441c830711ba1de401e89989b9b452c6e6830710ee21e48a38fb1050a19cc33881e10cea1aac30351478e6e25cc4f34dcd80c6016455782850f1e37328a1c0f5228e134a87ec1a10ac13ffe206840b001a057c1b08fff213740241e943f784420a44017828901ea0a34149872107ee02d484d914d15da373c60f881b0f1e17f43908dcf183e3d247ab8c5b1cca373c60f881b0f1e19d48a3907a95db06040c2803f029601e428c8aeca137057c006851705262a242a3909b0f863b4467983611422054a84dc46b1512145c14281bf112244ac6ae8cf287ef0884148828d0a2e0a4c84d840d21fa0d8c25e914307ee45345448d7f1d8621bc1e586ff136d45363e888ff1b063d221fbc02f051203d414687c304fe3d247688c1f1b4a0fdc8a5c8ff128d0fde01785171512200473483f7136e39d28a1d09b21fa12f428b9143126a2a244018ec2a28705ac84d90fd06c61034146851705261c841108291005e0a2407a91431e92206c3e1878f0f160a1489281bf229611e4895514ba29632b447888f311f20fdc8468d08a297246433a8d350de607843a380650aca174a8a1d0fd06860a44017828901ea0a3460d8c25183e3f347788da5030a134c03c894b111221f48a18946a293)))) (q (q (ReplayFast.packedGroup 6 0x24c19f41ab9a56143c6b3852d035545be6a681faa2d31e444715149810e2264883cc171eb540fe1f08d42973f1f4c3e186751fee17e42fe85fb21aa1f4c3e18ff70bfa17e433a81bb207e1ce43388b9f122e2ff4666503f8fa617127fbc6750cd217162cc827886df26ac38041ab87de0b0c6b588cf11c20dbc41c80d701ba171433941a9849e093410a821104263cac0d581a91d363d9c7d7c50107653df647f87e30ca1393e35f80211c9d3c9e47a89449dc315fc7704eeda00220626d1c71f011211e41018da3103128165028021003a093c123877f1dbb084c8834a059e5e28143c5877f1e4d2816126824b0342158c5d48df10a4636f45ba80bd140a2d6a6bcc06b0b7a2fea65bc7d50fa624d25e3c66f0ce2180c8a44b839f6219bc33885ff1597165c3564887891625e44434a9f801a166c81f49678f1a1872363c5d70d8e174a48fc00f06e23fda46ac721042d1dd67958bad0ac1182e65b84d28adb070c0fe4127838201cc16e8143159500de0928291216a23540dd84d100161dd41b8812702021e3c01b85990b2e19fc305856b22ee15b246ad169006d1dd601b85991a7a42d40dd81010f1e004426881250eea1f0c7d88803102e1abc60d8ce91a463614126861d0c3228cc74f8ff5018e22a42b085f7178e2ea23bac0370b2e16640dd90b50f1e04042b684d10016049c33f860b00d640a410b460b8eea23522b6c67f037615242b6856b0c3a182c41c86ad17b217fc7788edd0cdd23562ec803b0e06066c7764775854e00e41c18f7d0bb118561b8873f0bb10e4e22e89b483cb2e0c58940a18ee611fc53c89b6806f42d433f8037005a1c0c0dd83930c1615b42e9806b0142027430a81e50256060c6e78c1f1a7234f20f2c1bb0016079435586a90e8e085a30ac7c3037634f478888d4872719fc0168393013a45cc2e98671208615ac6bc43938cfe002c0dd83930cda410c45a8606872719fc01b802d0e060e4c33486150ba601ac0dd8d3d116a1e3441c916f11a9185633f83930cd200dc2b688b510710e4e33f802d07261cbc09287f8872704ac3e1867f005a002c1c985d3123204947d88f3f0e6d0e4e2b59176806f19fc016800b037620dc48f91710ba615242b58037006642d47c686ad22ea410c4b3839322ee19a21c9c12b0376247c41b85db224e1dd430a8253153e06ec4ac839301f23ebc30b461583761e3c07b86151f5f3ebc5ec4967a2ea19fc8b885d30ad606ec0168837123e3e3485a85490e061d1c0928fb10cd2176c143878f01ee259a821d0430ce145d633f91710ba615ac8ba9177824a3ec28bac67f123e19c48b9c12502b545c633f802d0e0601ac04e90b5037604948b8878f051145c60dd881b184a3bc42978230a2df14bc07c8af11b9e348c60f900e805b175c01685cea2db08041328182a2d701bc6f451698b3234f2704c1c3038a3bbc7044b81970231aa03bc0771871459e2cd91658ba6175c36387470d561bb40f2516389323fe28b0c213064a322c505515f81ce33fa8aec07b01e6061286dcf09025a04cc30e86190a96153c76c8cff114a34244a8898721b5456e6f2833ea2b33c04138515781063d6a307c46d0c1d37de06284a51bed2bf64098afb8d6618720d6c1ad1d4e3c0457e83b904e209bc10882131bd6073c57d4f018a0a3c021dcc1330771418e265906295f706b47278afb15fa08546f8850504da09bc0e683b89a371a7c2a58d1aa2ab0934124841d1bd5454e169843ca2a3153c2df514f826601c40be51099d3e44228a1c4370379450601c88550af144f643c80670b5944ae1af84c0a14b01ac1a043f781920fda7ffc2131ffd427e124825b03f5427610a8324a12b433c0cf81eb04d609c410a850116f5422603a8b4ca0630684361502793163d2a7d2cee714663e9451b4b3f88ee11c40f98b3e98ef1c8463b8f489fff13141264fbb828e3b127bdc12d01ce05f27adc13903053c0627f8ff89dcb290c61f4c2998523b4646e8c449c4f41141384e218832104c51b4d53928a389c1d94cfb93122c9a661cb7f18b52cfe797824a8223041c0884a43868a42224d9c4a5018a33ea4b3c81b1a4a1852460c7cf0e0a204a29cc7c90649118e6d3881888b7218c1948323088601442ca890305e511663a786b70d490fde45685f71abe0d521e5c7d514fa1c1c40b877b0d490ee60968de8850b283c6bf42839cea43d44db4279919e238441c422d81ee3d6c4a541e19a560f942a341d7920223fc0b5402f83c2290c14681d705260784276802f045a0f941f58539077603d44b38cec845b0a4c0f084ed03ae343c261802f0a2e0a4407a853b045a118c233827907a60d0c6e28967067e0ce403582a7030a41641bc422d83c200bc687829309da0a4407a853b03ae13742618517045a0a0c1dd8cec85073794600422d92ce37941168895067e01ac48c818502be2bc41e98fcd1a1908b68a0822d02be0f2c59f827f06da2304761422d87b623c445e8c6108b23eea0ebc29103c2343c14981d705061aa435584ed09ba00bc116828d0a2e1d1c3a283bb156a0f946f283d3067e057c48c42838d521aac28b87fb141e35fc4bf8747051908b601781d70526078427684e71a1e08b46f28465078e0a0c1dd828c85071fec6a9422d850a07841168282850b0d0c0f084ed005e03d4261812b1e010a0e28b853d07b5) (q (ReplayFast.packedGroup 6 0x41b409982a100da070489082e707c2296c6958a930a8e11ac1cb81f894b706ec0e0806d0266296c550889708f207e45858b051b4a383c134826b14ba250a52dc4c305ce238c1f081bb038201b40998e9704d209ac27c84ff0a0a1f843f18a5b0fb6151c23581f916162c346e78c7d1d4209f419286af234e1cf424591a5152a09e443b89e6a34f225c7a589d2a34b0f842a38ab511b24116470892c9d2f01b40998e9685cf06ec0e0806d02660b7417391a50a0e24048228268a34b0b740e0806d0266455c5778af31eae383c55f8d9918b609ac0fc81fb08d611e420982690e061b8c3e181bb09f213ec2808ff917322e748d288990b0219dc4a2882911e243328d2c7c303761a1c8d287250d4239dc3f251a58376225c8d0d0c517e5448683680e101ee03d40498239054207040368133047e130c1f791a12242060a8d1cc45138f166439c42e783822a745508a93099e141c4808269165a2cac5978b6b1b3232941d981f903f60b9c38d89c70e1e4374530512195de2bcc7078d9904d207e427c850708d644828d0c3ef0376238413c82f9154e35ac1f782c3145640f44788d3b125a1f8c1358b2d165636946cc894103f207ec23589cf1542151a8cfcb2f04d141b604982a101c603bc67f80f701ea024c471827d099214645a8823f047206ec0e1906d027214041348b2d165636945b58d99233a110c0fc80850d0e0b6416d827907de3a14667519d87560ecc4538352999f01ac0428c690b3211ac667870303f9460609c8903201a46041d8506d81c603bc67f80e101ee03d4261906d11c609f40e184cf0a322f241f08d6b11c209e48ce82f9145623c469d892d1e021f8c7b18b2d165e39bc652900d14ca1d744fa85f4a33b130c83680e101ea0f846b582a701ee09e407180ef19fe238c13e81c3047e08e4236808303f22c2c5828da51692383c18f8449234541b607b80f50126038c0778cff20da08fc11c84c303760d0c471827d070a09e41c582a10386467c1ab840f234211b404181f916162c146d28b491c1e468c224919d064e225c55a51a381ee06ec049826904da04ac09d87c30cee24cc3388d6f0b314686679893ea33f070c09c850104d22cb45958b6b1b320eac16c82db08863ac40fc519d89f21414890ca930a8d41b621f88e304fb13242678ff8812703d407b809311c5073681e8f428127448404980f701ea073483681bb0f22205c60f8da5128e252c72e88f1111204e4248827ca0db03dc0dd81cd01261e4440b8c1f1b4a30947468c1b1b0a03bc0718179129620f45168a37093a08e4267826b08963fe40208cfe839b03dc0dd80930f22205c60f8da5184a3a347788c1b1b0a03bc07181cd0272433c0c189471202327447b88fd19fe3abc0208c8904d6085411c906c90bb21740228e72a33709f44a7827884fb0f7c13e8278839b073407b81bb0126461a32bc46b19e6123c24884970e422d322c5c58b0cad46664708d3a839b448407a80f711e207341ef827905f228ac698913506b20a9404f519587be0f6c8c7c2f904f1112e137844b04d5462642b8278839b03dc0dd80930f22205c6ce80ef01ea038c47988f910623abc5ab8e8b06a22bd4099803d01ee06ec47f88f101261e4440b8c251d1a306c6c2912101ea07348c481c104e209ac529823914654626247913905ea058c04f800f058a44d413c5139927e09e20e6c4f9207a09c420881cd1d35448604980f7037603bc07a80e3231244e43c89187102e306c6128c1f1b0a3bc46ca8da50fea44848c585231d162ccc8c788f311f220c28c7c1bb0fea1e448c78087010646548cbc897129546563a184932321463e69583e1030604ac1ed82d92326225c152918ea3270c9c19184150581448664e91211eb546465478d2b07c2151c2618e7112fe39d44f589f312b628c28c7c493151e27bc0c18f5b025634ac1f08bb907b2151c3fb84af06b639c4511897f1ce9463624990c2a1d719b424d90eaa31704cc0378e5ca31323c407b81bb012644e48c3c7911b71461609d81391269460e4b889e6a27303d489c5181915a0d4a8becf5722f3316c73b409381ee03d43e987d5012645c64978278a2930b1c1f78491151e0d04152833904163e7217dcc170305024e07b80f5173e038c07787c90f9e024c3888f2b064a1c7c38e87d50f8606ec17d914922e10bee6f481bb1d1243b417d8f57193a316c445894a85f74514876409381ee03d45cf87cf037603bc071809300e23a2c67f8c831036307c6d282fb22f2222c8be917f993a251a8bec0871d1145e66df81ba9d130f7c3ea8d2b1d11024e07b80f5173e06ec07780e3012645f48bc4ea590d60144752517d81ee45ee07a9168a2f31f3c3e9881b1baa307c0998da5000e2ecc2ca886310fe25228bbc843198d3a263ea87c322ed024e04980f701ea03bc7445177854a2ee2744cb9f0f9e1f243e987c31d121e2c6ea91758256187e339861f0ce145c669583e117713a267958bad07723a22049c0f701ea2e7c3e787c901de038c2bd80930f16203c6418f2b1d162eb41dc80711d11024e2bd80f701ea2e7c3ea87c30376024c44c8087229234ac1f091710e3a1c7c5dc5173983a206a8b8cf391035024e07080f701ea2e7c17d87d5151e024a17dce670375024e1f78b9f0faa1f4c3e182a5091e06ac74885470df621d473885ab05f6) (ReplayFast.packedGroup 6 0x225c0e782e105421c2c30a84749147067c0fc4615810625248ab87f511fa2bcc826906c88eb06ec44b82a108f2020c1f08d2b0c2a2bcc6cc904d14fe0c9c16c847512921fd447888fb106234c41ed8e8b06b200f40b74475810611e419382d91a560f8454987f108e9185669583e1152627bc33b87f1126a3a445da861508ca21dc18346158fe20f8433b8d2b126a2ed45498d631a620f6c46c835906b604ac511800f1d42185239fc5690c751c2e23c80831526317462a8ef11e66365453f89ef064e1fc416c870b07c234ac23ac9351ac634c474888d906b6261451189d30e9a25744b084748e1711e40418c5d1e663c9477889ef1b2a0c9c752832918a6361462d8f6d024e0b7c7b382b312ba1e1451b42e181260b9c170847905410b8607b81bb05ce225c17086df9c7e325a30ac5690f3a17e431d42e184720b843c289fb14650b8611c82e701ee06ec719882f039e225c170840112c228bc451894318aa29fc7de89d30dbe0c94638899c85c303dc0dd882d0126073c173889701de03d41708615128631747998d9508ea0a8230aca930376225c47888f511ee1fc41508d2b01061c3c7488f25130a2c3463e89d885c308e417380f7037638cc4168093112e03bc07a80e3064a3cac59c8de9058201bc1948b4b209a2c3462a8943054236c40e08a94839f03dc0dd82e7112e08e407780f501c6073c6298c5d18a236147468d951b1e0b8441689f511e638cc7478a2f12c219ac4c489c11e5645ac30a466b94be29843f08c168c2b0c9c19482c11666421c2918dbd09fe04cc0268ebe88eb020c23c873f06522cdc16042e1839e315453f8c5d1e663bc46298c5101ee0b9c11c809301de03d4071861505c111be28c8e8b1792423435242e1837627bc44b81831eb604ac09983b90a3233fc5a88bc906a217cc886873f05c21c2c23784751e5e3fe478089f915c50b863358371208a0b8239fc4791eda247a335c6770b8a19ac5ff89ba8c2b073c6288e4d18a6361407b8239012603bc07a80e300d6021c0bc806f01063aa430a873f0fc6193c7478d568e7f1714335c6870bad185634381bb11e2240447f82e104f218542cc8e36839f03dc0dd82e7112e09cc0e780830cd5073e07b81bb05ce225c07780e3039e3a2c39f88311a1723e44a1491f9e4a3caa39fc0f70fea06ea335c0f701c603d407781bb05ce225c33580931a1619dc39f894311e2240417086150ad2247a0e7c0f701c603d407781bb05ce225c33580931a1608e409981cf128542362f9910c982f0c947804c1385822cf659d8830839f00f433b81bb112e23c448081cf12ba0b8400785690c2a11e40e08a5713a631d463f8d851e6628dc54ac24103f1295e52c8a4f14ae28bc138872b9d1a326a170c6770b8a126a0e7c1bb11f2225c4188d0916762e5c2f981cf0d3e1a847198c9b192a3a346ca8a7f23260b840268a9504e209a452b82130e552a5627f8a590e57394c23a91a6839f06ec47c8d090e562cac64a8e8f064a1f840e7827104d6294c11d8a328e5706ec47c88311676225c826919300a2013439587db042a4434594826a8e5706ec47c8d09064a3b5c3f08b310e1e0a82335c1bb010e1fd44a488f911e620c4745813305f50b9e07b81bb0472024c07780f501c62a841738a951132021c60982a10cee1cac4a581bb167a23cc480863d1132021c609867718a6317462a8da51de23ccc7358ea102660ee43358c170fd23f1259ec63d037622640438c130cee25246298c5d18a231546d28ef11e6636546c78e6b1d423d6c09983b90a46001c5998b3d0cd61f0c3f486ad0d5e305c417882d13ea464c532850505e5305e28c8bc916a233fc1a885f3182e1c348874c178c1e37fc74d8f2f1e0227e4572466b90521c0c6a385bd0af619aa609c8ff200627ba395c72b0db62a5404381bb11322a8415087ed10521de46098ea1025604cc1dc851919fe2f2460b894918a631746748d851e663be42f990e71e56353438c824b04ae07ea60bc1bb11e223e4479866f0ce234242fd85a32119304e60b81ba952b1a1c39e8c1305422a545f987790c7a1e7436d91a10b2e46942e785d70f822ff2436cd9510d92fc62cb8bf0a34b2fc471a51a1837604ec47f87e313de2bc45778f571b0a383c7268c5b1df23df432789490fea22048d04a9583762a5430487eca34339b42c581c120d12a563438a948aef1cf43438aa10aee2a5654a87e90d5a09e42cc8ba4952b06ec304c8ff228a27ba2bbc6f71b890b9e0498aa101de03d407180f701c20b9c3f887eb0fde1ab431e8609152a15dc1504a959a8e04ec55081bb1d4222647ab8c5b1cee0f8469583968c132a840dd846b158a124c55a808313de2bcc7ab904d18b615dc44c8329054e39dc89045778d0e159431d88cf0c121f0467042e795420b9c343873d1d2e2fcc245863d0f4e268454a89e685cf0b9c0dd8ea11132021c5798f57209a316c2bb846b158a2ad41938329092e0a9c89082dd05b633fc6f48e9b128a0ac464e512187c2296e1ab8d6a8aef296c0dd82e71d423d5c62d8af3209a021c44c8aa1128a39dc47888fd11ee19dc836883b218a15da836cb751ece2ccc8c94e9795421a1c8d04a5b95420f8469585471ce225fc8cc8e90872f151c6a88e7085cf2a84095813b0272461433b8d2b219a1cd211cc09301ee03d42618239047e))) (q (q (ReplayFast.packedGroup 6 0x3c4a4d8c2bb0126076454980f701ea238c15e823901de038c3c2823b04823cb41928f2b077237a44f7826b00da141452a84ff1e023d2c23b81f9160e1bf66c28a2e8577024c0ec8a9301ee03d447182bd0356073c11c80ef01c62ca45958d851b3226c423786fd0fb63cb479582bb1bd227d477c806d145e09040fd89cd03f111be6c2813b02660ee42378f2b0f0a3be237ec0f701c603bc11c80f50126238c15e89b1165e32945958d99165236140ec8a93037606ac0e786fd1e5a3cac15d8de911e627d477c806d14be28bc12089bf03f526c65948d851c65157e042806d1c96157a424c1fb1c0a15760e08f2e85772cac6cc8f2d064a36f47958b55175237a41a8806d123e0aec7fc847711450aee59c8b2b1b322cbc0dd84010a0a262c2388ae105d60aec5a68d090e462574444855d10911bf65948d8515263a3c47141d981ee03d446781d88aef21f468442ed99de07720ecc0e101ee038c07a80ef012608e447181cf03560af417682a10376463c1f781d919e614ec29888d906ae448473c88f1058e04ac49687e30aee2ed47198e8f1e5a09ac107823b1c2613022bbc0f701ea238c0e781ab231e33cc46c88f10376362c59641d9835603d407b88e3039e463c1f781d91ce2151c7d5903c8607070413841d981ea03dc04988e3039e06ac8c782a107de31a40718239057a0bb421f8511121a271441c885706061b6c4d88469037e076437c86fd0de6288c2bb834307a60f5409588f1125a1f8c0b7833f02ee1a1c4148779144e3be44568c971cde193a513c83116ae0d42511c0f701c603d4077809311c6073c0d582bd05da0a840dd888914461de43c2879710523cac33b8687077237a43f188ff0e4616047004a23857a03dc0dd888901ea024c471895d0472073c0d582ed05423d3464a8a7f144623c447f873922ea1c8c52b89d0944722247a74577a31e0a84288890d10720c0c4d884690de61bf437c81d9037e1b6c42b843f07de31a417681bb11c6288c34388290b9e3edc3bc854911e224b45f6813b0fc63c4c48f8a3f1df215dc5138c9b192e323c2f48f331cde363c7be8a5f1386428a51fc8311a12394c1928477033e08547b54a279df2361c4a04a238542463c1f7838d07a60f54496816f02ee0cfa4e2c0f501ee238248fc4ff0426467c57a457793ea2df477c438792be3c8c61143039ce20fbc181838707aa21bc51f81dd08d10c0e1f7833885db463c1f788e31a56238469d82ed11b20f543f58cf306b63a440f0830310710e563ef857d1c010bb669583ef1a7623641ea8cf306b6078441c8a2305da39c215ec1ab01ea024c07b88e3039e0af212cc25903823cb43c28f5485cf2a84513863c857b2a84248918f07de0ce4161903d072a40820d5c0e101ee03d404988e3039e08e407780e303560b9c4e28b37057a124439e8dc51b6a15dc385c87704f115de248868707de238c19c833f1f260b1c03589830aee1e9c5f942e987620ecc1a98b5117120ba428c42bd81ee06ec07080e301ea03bc049823911c6073c17389c5166e240428381ab0d0e04e41f782791286314c62e8d851e663a345678e8f1c660ecc16c863f057a1c2c796891e966f06ac09c88e305422edc59b827911c20af45fa91a2857b06ec09c8e7718a631746288ce91b0a3bc47468acf1c9a3d6c03685191bd22d445e48e33057a08543c287d90896433c7aa42bd827206ec79587df219e40348c085f50a0220b415e4b378d0e2ffa4e2c2e701ee024c07080f511c6073c0d58687138a2cdc5ffc4911d2e1cf486287f10fd61fbc6e28d2d133e3fa259bc0e101ee03d404988e3039e038c0778239035627145db82a10376222459b84fb0a020af64a38c5318ba3bc47ad806d0a4633fc5998ff9057a258423b819f15ad2fd60dd87eb103a33844a3806b17e92ede0dd88f112061fc42e28738966f03dc0dd888910fa024c150813901ee06ec07a88e3047203bc071894718a631746c28ef11d1a2b3c7ad89ef076201b45198e8b115620c24e2c0f70376240428380e101ea024c47182e701c603bc11c81cf03561a1c09c89c509221cf41508dc51b6a26144ad8b3714ce1f0c5f9863d134a09e259bcca1194e361474689ef146d2a56533907104e1271607b81bb1202141c4e289890fc2298453349c581ee06ec444887d1202141c07a809311c6038c0778239152a2c3459b89c51c662ed66c58c96966f03dc0dd890114c3362c65149c58376222443e8f131db229843ed89c3138a0a84795838f15c701b46f44a95994a32647198f13145e26f453042e781ee024c0dd8a9312020b9c4a349ef8f0a08ec3cb8f2d04d12706796820085cf038407b80f50126238c0e780e301de08e40d58a930a0e317474681390376240456783b305b20b9c7998c531b0a2a8434383ef04f238cc747870b1e5a3d8c48fc2691c46333a385cc5d1d1a3ccc6298d851c663a3c79682690e16388c23881f88e1731747468c531b0a09a4138823b0fc23d32173c3ef0c7d06ae09c81bb07de06ac5508a93112a141c4808d5312920b6462e8ef11f5a3d6a0d5c1bb02720b9c150808503063d5c62d870b128e12441f781bb11e224043f881ab1d222edc810470b9cca06ea173c1bb02720b9a30ac2c5066d11d644a8e7685cf240c150808505c345140c141cf81ee06ec11c809301de03d407180e105ce) (ReplayFast.packedGroup 6 0x13443c88cdd139228da611c8f107a9284e801817c8b731e6444a8ce91a463c2430e86190a9e152c2dc813322aa085412f895121b6284c79d45b982fa2bbc5798f571c1e39ac62d85b912823cec6114cefa14a2eaa667c06b1f4e1802661c0ab068132562618d0c98870a9c19b4c2391f2342260bc13b1c6905fe09d817f1c792ffe33e8bf58b2e175a5c3c10d0c750f2e09280f9176a06048ae84d3025a04cc67f8e8b17da316c6ce83cb170e0a821e5c2a11532309c3c383ca97db252c2d387f5176f22046844bb59b9e3d5c60f8c5b1296225c5508a99170f1f547a34b378c2e186435b856092433f4c2fb45b988a224842dc8b3696fb1ad412445b98fc209bc13882110dc21b9c2dc492188a22cdc3f08920894b06840fd42b188e60ac419441d3894a1d7c0e94b3f8f2a06841244add972a2b7259bc3250f2a2e1a15bc2b7084641f258bc2a706712b7619287191a352b063b08a64952b33fc5aa4a579a9a00540454a3f8f3228ca518c6bd0d662742511c041024921ae4c487e114cd0e4e4c5844313b10d4646588dd10710ba67ab82e88083010409c82e91eae02ec0c042e998b638c214cc71b064902ee049829c8087010c480850702720a647188c5d1de22b3c1d982d9144607040e180bb0302455c7ad80e701f23924035882b105e0ba424b8ce306a102ee14c8a230386070448081390a0e38c462e8acf07660ec46288e4d1de2010c0208181012602ec08287ad22ae3d6c724806b010a378443586871efa176442d83929447240409c85071c62317456783b11d1a3bc414c804304d209c425280c50fb604e40c08f5b012601b46fa49c3911a342244fcec10b7a2ddc5d9859487271eac54b86870e7a20a43f687e9197a159466687bd228e16641c9485f96ee310c44f485b8aca15a42b3862310b632f447385d71a5e22cc2cd85970cde003c35680d50eed216e2b285670c46170c65e88e7116219a214cc13912020a64049885a8533010414c485ba28a06020bfcf5902fd1ac64a38cc30c3916a646588dd21bd114610a87db04dd074e45683531abe17da021c901228a21a2020c9010a0e04e43ea804110b6217c22881d3008621a45778dcf1eae383c6c78c1f18b616a41388a6714fa25243aa86e10d62270c6204869827206040098f5a83a71f544808507027202cc1d88b6d1eae2cbc0c080b90b5102ce05d80c501660602021c1390a0e24043ea885b08a2010c16e8007160221a44a48eed18ba3bc4746915704e21b840e94869862a45147ad485b80821f5448085070272354c1d98b6d16d62cbc6ce8ca30b5209c453e8a670eaa1b8435889c310b6114c62040438faa2404283813910be11447248043009a3d6c72a827088a311442278a9490bf217c434894914ce284e6c78c5080831f5448085070272309c8728c31184a30647788e8d159e363c0c085a904e20ecc53380130172010418a885f08a239221c8c3911b8927be54b90a9150d273621c898087230e4441c8a15142643c42074391934a0e4467249c5941e28446a38ce313633544207491f918a36846bf4849891a44e20ecc8ff03b117ce47881d91a7515de39e855f8d0e238413c892d0b3238dc2e7446f825604ec09c893307be0be41eb8fe1067d0e4650b86ac86a30cfc1c8833c85d73f4c2fa408b8a462b7404542bd8b8a175a15dc83104b322244a542399112250a0ecc7e32019073e62e894a82f3078c1064093812605e415041ab8f0a1e5c19241798126076454982bd01ee03d447181cf0356463c1f780ef01c609644c487e10e1e07140bc8cff026601b411c8b2b04e209ac2828e2310922c14593858911c209e4496894f203508e68c783ef1b322cc4100858908d62384496901a82f309640e282bd0e1e024c0ec8a930fc2262407b80f511c608e407780e302f22ca45958b2f1b0a366453f8b31194a0aec0fe8f2513aa2764120895d1df2217215dc477137e3c0474e417984b2071415e870f0126076454987e101ee06ec07a88e3039e06ac8c783ef057608ec120826b04da04ac09d817909f213fc7808d59232a0f4c4df896119e624b41ac8ac1058e3d7a15dc259038a0af4387809303b22a4c3f089890d4603dc0dd80f511c608e41a88e23042626fc0fe8b07161a361463e8ef913aa396c4ae857684b303dc07a88e3057a08e407780e304b21e5c4af82eb057607040e18a370e36068464d8c99164a3ccc58b824b04263cbc42489bf084e211c2af42bb8e3606843cb82bb00da11bc64d8b251e662cfc0fe446f92be28da15dc71b0342257c3cb82ba85d71c6c0d0895f0f2e33fc03681c1057707ec6ba8b0684b30aec04981d9152603bc07182eb0fb6085412c8cff02660704135425981ee03d404988e303b22a4c17589f7042a1f6c4d882bb057a08e407780e306a207040e18519179211bc13784ff1e0209644b08b23193228c2237c9f7042a1f6c0dd813b08de098c6508a6511e617cc5ad8c8f1d1d0d4604981d915260af411c826d04d613fc7808179137e067c7b542eb93620aec04981d915260af40d580f701ea238c11c80ef01c63cb41928f2b077237a403689c505d6326c5928f33049607e410989be85d73cac6f4832516aa3cb477c8351123e26fc0fc82eb0a0a3d324e2ce23033e3c0413449bf88e211dc7fc42eb961a3d3451b8a33131611c4570895d05d6)) (q (ReplayFast.packedGroup 6 0x34ac649912c802b0a840928297091e01940318a2307ca082454c80151a1e37940f142098faa2eac2688df500d6306c7f18340802b018c51183e500ca0054355848f153224342a3903d12ea27a40f188771369078e7f88c0080c7019400a86ab054204942478a8f00c60834507832b03c220245788dcf1f9a307c10589751dfa1de43b28e130e0608243a18813174e078c3e98c448417283c54782a1091e359c1998331013e082c6e28db5133e25fc4b8840f10720894259c8bd09810cce5078ec31cea1d943b8899f12fe3bf420789711c761302198ca0f066229046bf876b12fe103c2608343067a0a9c1be43318d521d943b687f714e634cc45888e91b8a0cf43a182d7179a1a6c018863a865708340318a8f00ca123c29e84e71a1e25fc699802a841b018c54782a1024a019400a8297091e2ac45d587f700d606f41f28d2b03c224d47c08da0837b20245788f5719d23f346c28c5b1c61018e54782a1024a019414b848f00c606f41f281e1192610c467741bd80c610245478065002a1aac1508125052e123c4048af11b9e3d5c6748fcd1b0a307c62d81bd1c6225d46878efd0eca0834709820b0e8633d40f1420d86560cc4103c209087906f64f98a0f0f2206b62688a3280c72a3c1508125002a0a5c2478d67040e2bbc6e78f571b66307c62d81ad03c2151c09c833300c639a4854406385b2018c3e187650ee21fdc6fa89031dfa0ebc4b883430982103c4bf82fd1cfa39d2031c2d90d5235fc761899f12fe23c4184840f075e00240318343037a1304106876b0e063374520420790123dc449a87f71b4106b629e8d67151e0a840328015052e123c0d68d0f081e1e446fa8ab10966206c3e187031d8632dc7ce8c44835b10344bf82fd09ee34cc41c8a0f116239d2032c2a1052e123c1f78065151e081c09c880915de373c6d98c1f035a14ac6b385471ce213ac4bf87911fb63712295c2d9151e0fbc14b848f0812138c161854709f20eac1a18d6b156e0c2413c8009001a048a0d6c3ef091e3eac5478d670a8e06b47384207951e123c69581e11ce237940d6c97f08d208146e2406587de005435582a1024a0a5c2478a230faa01946fa8c251de206b41038f53207a14ac2378839058e4124725834106720d643b9876f00d602ac8c78d6b02fa16ac34e80cd182d14ae103903d00ca123c29f84d9060a28847258838835b288c03282a10faa0fbc092848f035a130c7388bb91bca3fc20d6ca23002a1aac295903d05420a5c3ea80651bea30947468ef11836348c674879107de288c1ad883704f222c4459861d05ea0f540958de502fa103c00c912b041e092412686bf099e06b2295ca2306b620dc1f7848f0812138c16189b51ad622c471b848f0a6e14aa032c3ef091e2a642758547207a23341034015891e1cec0328a2307ca005454c868f09d6151c4668e488d1f00540328a230e76123c045ca9907ca3ff4600903d192100560328a2307ca0a843ea8125052e1e446fa8c1b183e33a47e68da5002a3c645d584d10706252c096813300d6093c153801f17ce022a00ac065002a287c15082970faa37d46128ef114460f9439d848f1c92081c725883908df11bc17c868e9c970f942478f53058e412419c83591bca39c42078d6b019e1302103c3e5091e138c161893f068220e41038ba69c9314dc81e8db512f224ae49f8838802b0a8414b812500ca1f546fa8c191b1e30947788c1b1b0a348c3c88a2307ca1cec2478837002a134449584f90a2214dc81e82c304f218746da8dc50682256c4c289b500d602ac5168a670db63dec8a78f090a9e152c47c8c2e925701945118297002a13441ad84c307ca123c49582c3116235ac71bc3d91d960d02495c297054201945118015098613443ea8df507ca123c4958de191620bd2495c35b184a3bc4095817d00d60cfc6f282f7081e24ac162800f01aa3546459912a925735ac45980cd045244aa00ac83505420a5c09280650faa37d460f8da5184a3a347788c1b1b0a33a43c88a2307ca1cec126824f041e2ee46a8903d1bc2288c1ad8a33146e27cc3608425225606b420780151bca24aa6f0cdf518363f3478c8ab106fe04ac4968fde9aa310445e0cbc1146d2ee615082971bea30947788c1b1b0a33a4247853f0a5a37143c8824f033620dc5dc8e71136a2eac36d801522112ee61f2848f1bca119c588820d06b601ac495cf1d07a5019639d82a1024a0a5c2478a8f17720f9469581e1098633b471b892b1bc21f0c3e98e891aa23b0c7488bab117e12cc4d0806b00ca103c219820c9bc337d460d8fcd1b0a378271bca8f0e76123c8618dc50d5a267c65788389bc31e4441a892b23223c64095837f068635525dcca8f0e760a8414b848f1012373c60f8e3707de2ee43e18df509d6378482a85469beb1e4440b4bb9a2920fbc547873b091e37d43c888170fa631145dc850f1c7f36d48568dc49c6f0a8409288091eae316c5788d851f9a33a414b8df51c63134482588fd128d37d6547873b091e37d4709ca8f1b691cee398873a9beb25cc86186ac9bc32a3c2478db487db359c4ba89e883c7283c3818cf9133e277c77e87790ece1e84409869d0fa60fb2032c1e300ca01743394da1a1523b0a6c3c5490ba935d61928d529abf21f44a44d53928e252c4448c9c8e0f1c1c3e788189a371df43e488169a1b) (ReplayFast.packedGroup 6 0x5c616e81c102e20c8a0d8c1a10112330c5e28c5d0b7a16fc4a2855111ee32744188b95157a165422d804f02e32d2c58681fa82371edc0b8800b0362046c8234171825610440dd808905a613140b8843d161630cc0cd860f03f6080c75081c115e60c3473585530b7d08be095841103760224117819b068a06c42628b0b0c1e07ec10181c1061a0aac0b88c331d4203c45788af31eae3f348268c5b19dd05c60b8829a861b04ac521830d1cee240c7a2430d825630cc7508af115de2bcc7e68db31cd60eac2de8ea5061a03941be44c59b9e36947ad8e7718650d160958089036e0024005801102ea05b41a2867b1cf619a42de85db098a0b6c57244c596920c8c1568d10845f04ac2088089087a0a9c169800900160044018817502da08bc33d86690bb613143db8345169239ec19483230b7a11b4572c2dd1d4a290c79780e915a11316129834516be2d24194832308da32421a2cb0b165a183c61b89050f920c947fc8345098a084c5724d118376369473d89450b7e3e0c64e4d0d88e637fc6e3832899df0df482e8944873f0b6c16e83a7073e0e9461f8c37165e2d82661cf3316c63654307832319230b747724c6d8dda1e82621ca110a1e39d260bcbcd150a279a5e6c99f06a12ee62488db4956f1aac35487449563240c510cd831031287e6b68db51b8a175c820897f133e0cf4033830892a7067c0f58ff9213a09aa49fca0f1a8d24ae21c84311df90ade20a82b691db176c2fc80f70f3218623b9c30906791d3e3a780f11bd11d3e0c08185007e424a00bcc25183e3bc46d285a70e7e096468480170e9e03d4099818300da0a5a3a7c01701e23c3a39fc8f91abd005e00b8181030a005401f812d0e7701ec67f4713a0e209b200bca2318da005a34dc7390cde166c33c85728d1f27644ea888920dd18fe3a8875f049116e683490bf04d514ae45888e48933297c4c389890b2508966f485ed1d5d0746099806d02f902ce1f2805f07aa003c17c8de501aa20e4738840f1166130204fc2c3058e40f42954017802a027c1128d1b002e1f546138a7d0f121c2457c8f2b064a2d440ac8af11eae3f3462d85a7128e252c47c8eaf10820e0c1be84c7099a0d54780812d016505660c0818500f20ee200bc49907ca00546958017151e40841528d5b1bca25fc7f240179a56005404f822507ca3d245ea8721002e1f0c65b881b1a7231343bc86790a7a1ce433a85990b2e05644db8a830ae619bc1ec85fd0bf607422b9c67502c6197439f800e82b334ac1f2840d1bca34c41ed80d702b114f644a80851805126600a809f044a346c1f2849119e611f44768f4917aa1c84383850f0f8632dc40d8d390f123cac5d68543189a3a447618a1b097a0f541ec833505f204ac0b189b71072060400786f10df620ec57980110ae617542b18e6b1a390896112849119e623b47a4850f14222a243e18d60844b08944768a7d0e06022a112c225054a13b220dcc93067d027e6128ef1030204cc0968015030a01e467f8b390a322d447458c1f1b4a306c7e689471296216404f882d10820e0c1be849906a9027e41888a700c70df41bf841b057d00561508297024a005403187910412027c2688017183630946748fcd1b0a3bc4126824f070638cc0c082110842007c0998dea802f13445d587911a3637d4383881b0e263cac23781810772097c00b848f849a120e69b838288df2bc47ab8d8518b634344a542099012373c7ab8c1f18b6346c38382091035027e2478483207a24fc23783ef091e14f404f83408a7b0a84092829700c61e442418d2b184e306c27c846f07de005424780b504f20d0403585b90155120e23783ef052e0a840318791024a005424783391bca463c7388547154a0d0403580ab013e3e9c44a8fa906b23bec49a816307b111be1f782970542018c3c88015091e120c4a98fa9184a3bc42374483858e0a5c15080630f220054092883906b60b0c81e82c507de123c7a9800f0a7a39c46f283d30c7e04ac7d484831e5114f61ad82c3207a0b1c1f78547154a34ec6aa8d3101aa37946a8840e866340f4106c8df119a24aa031c063052e0a84106832b8f1e238a106c06309d60a8400a848f041a08943ea8c27199e30947788f71030204ac195833105860b1c295c92d05e90cc61f7834086570fbc688903c844b2a240f0420d80c613ac1f782a1002a123c51188091512373c2a38c1f1ace3ea41618cc280c70a840928015052e018c1f288091b9e3d5c60f8c5b0e0e019440b881b0f9208263898d7480cb1e2c3bf8d7480c7049400a8297091e019460d8c25183e3f347788da5101206140c080630b4e01ac0968341054e0e0c2628208841720c44c58e528413252c4a3837d111221640bcc35516ae20c2032c2a1024a005414b848f0e0e019438e87131f4e18fc1a0820b102e1dfc3c783250412288c7a98de502f204ec47f8f711eba3d5c444887d18b6169c68441799f4e1c7438186751f163f0c6b685970aca450c0bc420985420a5c09280150416205c3bf80650e3a18fc3898707091e0822105c0150542019438e863f0e260494383848f0faa1f24104c06319263d5c0f1cc5b1ae9019600a82a1024a1c1c14b8a7d10362064031874f0f162bc47ab8fcd18b635d465b8a89091e34ac64981e11a620f6c261834301ae0de404f8c4280c7123c4048f710302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c67f8e8b151e1a946da8215156a092c24b819f03d63fe4280826c958f13442418a37146639f45a2896d18be148c6de81c1028608545638b2d04d52d1623982a9033e0c7c5a28ce91f9a092c1bd83490da139f616e8f671d1627ec3524e5989a2205460d8c251b0a3ccc51b860f1bfe25b45478c5f1b6a37c424b8ab48bdf36ec44b8479102a372c60f8cff1b4a32744a1442d84b619ec338866f0b2e17e42fd85fd0d5a2fec3628d3484b7227414f867b037604ac0ad8c3302ba055c04e81130ad235b42e98d410e0615ec2cc86650cba3fdc31d87790d261e84362911909a21ab43a687691d5239f4752825b00760a9c42785ee84b715a46a08d6d22321b1435687691d521d3434987a109a206ec3bc85d30af61c0c008819b037210b4208883b1d821d543ea8c9b146e28cc12d91110496084c5058c871712101c28c888100e606c212dc4d116362c847078db316be3b147218c9d1ece396467f825b00e62afa752c011105a228447b834910723b144278b6716da36cc01d8ce91f9a3674628819b04960dec40a8943063238ea73ecea9002239f43b9c409059212343b94e7d89a239f440a8ec1183630946748d851d1a444451b827112d23cb273ec7d514932a3c6b38ec28bdf13440dd87790ad2004473e84111d821f3c3ea8ea514923c0c62e8c9b146e17bc5194f0396c61d5471183829493134424780e9149228dc64d8c990eaa049c6a64a4989a2123c0748a4904d239640e181c116ce3f347724a4996522cb4674824b0d8235347968073149110b62b485d30b3220e44508d411ada1b1435687690e9a1a4c3d084d1037644643bc87030022066c01a81b9081210442168309067a3b043e787d50eaa317464d8a37146617bc1258b1b1642383c6d98b5f1c863964752c4f91d49396613481c303823cb45218cff12ca32741d845ef89a206ec10986d11416259464385ef1cb22e223aacb251e66092c12d81fd0eaa07ea760c815184a3a3461b8ea989f2141c752ca8f1d85227633d8ea51d823aa461981130ad2350444e4ea98cf63a94760866d0b36165c62c863d1d513b062fc86231d7f26ec2ec4ea98cde18ec2b28cbc9d4b19ec04e809117f630cc62c85fd0cda165c2e1889c8c5319ec0898c590c5230cc7f74dcb8382372a73ec2d1037200ea71bc48306f638dc1258b1b1642383c6d28943074639f271bc19f1c6e316c5a58943073e0c840f983229c6f067c6ce8127102a3b942808e3692a72d847e68b231b3a314c125881512861c2471b83a912a5120e15580fb09063ad274ec26d1d2708d40fe495396462cbc6ce824b0896254c40a46d1842a45822f7c1bb11fa24043bc8569002232747578b97172a3224632858f0da23e8c50585ef09523a4a74bc5970cd13a4e12582d3164233fc7b381c11d1301cc56346d18e9a1a84660896d0ba210442cb82d10d5a1b4401d4e7d874209ba24ec789146e28b424e8a0a9cd30c9464e4e65957e2c1272ac2111e5e3cb40cf81fc9c97049c5a5426796362c7c6d98d9904ce07f271dc25f04c2096c71d8ec49c932dac1d6426784ca099c7624e3b83fa2c345b64b09842a1dfc1264ad59612307440a4ab9a0b60c947958ff91bd211cc2658ad500fe03ec55c4e3783ee07ac0fa819d04da41cc5a48b2c9c63410c337859b0b321dc40078839116e037a5facbf50d5918862b286210d5a165c3364e018f861f4c6228cf893bb277473a4df790fe34226f5c341067e0b1c17c8dc9919a20e21f8c3f10331371e3a98c409b43360c7a34d61840e27a26afc7d512022882103ca3d040d35466c18c269a6725d44f54d29915a0d1c2fa4d119b8a26144d087d50a0e24045334d0d8f2236fa677c7891e5522f623483db07a6269c45e893699db051c3274cc391323bb2648c96f064a319a636c8010d5a2a148a349b193e226c2423c0210842211c7814afd892233b40f046b58f1e1ad41278b2119d23cc460d8afc8d6b1ad435f8d28982f1dec2ee86189213177c484864e979b0b741d74a4985ba2b1a2a9c37921ae0eba103c99f107226844bf8a6f14ee154c3d48f99040e34f446f883b109e292418681010ef213e4542850f0a3634ac6b38ab5082227c421e87bd0e0633043a1819b036e1d343b38009002200a4184833d15a2373c7988b5f16d618644478bcd10122b925e6c9031f752b96340866f02563b1447b88fd193a20c45cb8e530bee0b6c87f4ad196422c2c60f82491026096c84f81fd0eab01cc2368f2e840f26844bf899f1072154c7cc87a9061a343c2878d67156a27c442787b9040d154e5428d0f1df91316042852f1d2616f222dca0d125239d2177c2ef07a90dd638f846286e722647fd43458fd6351a186cbcd150a05d426e904e845f0aa4686417582ea305a0d8c2db08da37243074175979a2a148278a110a1e3bf46368d7e823710440dd80890236187c3e98903028e38042c08175128a317462a8c5b1e663a345678e6b1b3a183c13783b10b7e204c3aa8a430aa637da0bac147082206c40088c371d1a317473b411b882220e442b822f023605d40d8c1b722a505d60d0812b03760224004800b002205d40b6867b0cd2176c0d882ad061a0b740e081fb160e2c2c7e68b4916d60c9c1d5846d06e60dd479e430d8f1606841698e8b19fe20c464e83491e6a2512169c34701d208445688b210491) (q (ReplayFast.packedGroup 6 0x19ec1208c3302e61b1c70386c509dd090604e8ed282e719ec0b980a90ba618e40dfc3f9033105ce33d817318b202442d941a3911a220474141738a0606ec216867b1c6a32f41ce86ad0fee1dbc3b887650e9a0a7c7d887c304b623c431d85490ad2159c458892d1272141c42b8873055e13bc3a38199037e068c239846d05360fd4120836904da241405f82130286416c797807f02e6067407d80251af905ce11b823b047a3cf40b98b5c86d311b42398b2d165636945b58d9912860c7418981fb1c4e0eb40ce81431485090623684730a0e090440a878b19063104729907704261c4a1a7ce8d04d909066128c1f1e663a346d2826d04e2250c05f8143063a45ba0dfc1bf038607040e28069001e02d406f838506d2239c24b84dd15320a6c77e8d4d12b62ae43c58ad4834706ec283834f048208045858b051b322d247078d8f183a09b41388a65102a02fc0d1878b05350906039807f0be207f414d83f51a9a067c120813f18750d3e283834f0be207f403f80730d3e0a6c1fa8241102a309460c8e8d1b1e09b483b89931ca909061218237048209b45948b2d1f9a36941c1831b128517c65838b0b160a36647e68da51c1e30744a1826d102a0c6c14d83f5047608f41c1434f8a0e22741008b07160a36647e68e0f1b1e3074136890520ee299440a80bf132612a414d83f5047608f482d8382855f10b433d8e35073a1ab43fb8fb104b61d9431d8567125a141c2818cbd0ee20a7c3e188f10bae01ac5fd80df06860abc34f81c5069e11e44358f251e66329a1a7c25b085a19ec31d8567125a06ec458893910de215c283829f11e20d3c2358dc505362a643c88815096e30947998e8d03f608d4136434f84b610b433d863b0ace24b414f88f104022c1c5858b051b323f345b58e0f183a0eb4136881505b60a6c3c8823b047a3cf447142af8cf6175c5fd80b500d6096c2168e35073a1ab43b2863b0ace24b40dd87f7116224e443788571f6215a42a48503197a0a7c3e188f10c420d3c1574503885a19ec71a839d0d5a1fdc3b88fb1197a1f0c12d829f03761c0c87087150e12173c01685d70a92159c035809117f624b462c80df116e24e443782ae873b096c458825b0cf610b471a86ed0b9e159c49681bb0ffa24e442b8fb10bae2fec05a80a921d231640358549005a32f437b86db053e1f0c4788621055e1c541a7c34f073a2c1c60d82030d7620521cec715073a2ad4659895311ce2a644f3829b12b606843c586c2873b1c546e289ed1532256c3c486c303420a6a1a7c71508d637144f68a9912b61e2440a829b2062306a157c42d04b624b428380b503760a7c478850314ca32846538ca31b0a2b3c6d28943069e0abc2358473062637144f6896b075a2a644ad832522c628ba1a7cacf1d1a070c16d826d075a083c71542af8376096c478892d085a141c5328ca31b4a250c4468ca71b2a3a346528ca11272215c05a829f0ec63cac1928b8b171a3abc2c785f1024e22bc6f48343069e037c7fc820f055e0e7413747638a0e23c45328ca71d1a3ccc6508d851f9a33a4652896b156a125c3b1496b9b8a27b454c895b0efa28b23b1c0b50376102c16a895311ce0a6c5a6877f0ec5254e20683f51ce20d746b547638a0e238c14d821508a21d8c136814303d6416c31f824b0c5303ec2658ee48a0706ec49c885711e22bfc0d18b43169641344a98e0f1b66363c5868c5520ee250c4468f131532371455a84970a06266c6208c6b13fe2dda281c5070386140c13681f902861d846a68df88347141c0dd81a303860b6c18f8327111a3c4c47182ab0c52050c71341a3837628040d18f130563223415841a39402100c0dd88e30552436418f888d05ba18a40d1896b13fe2ddc635899b20ee328401280fb053525ae201832518ce25ac55c829a940306ec86e88e3168a28045018f2b064a3abc446910a968b43647fc8e9b111a0c944ff8eae95ff11ac239846d1b8a437454c495396862d2c6c78b0d1b3a41dc3078dc7102922760e0814317d20802314c1bb185e33fc745882d111a1a9488589f711c5188628390e1112e11e44a18dcb18ba314462a8f331b2a363c53f8203065229944ed801f0d822114617442d84b619ec2fc85fb0cc217f432d8bfb0ba634d436385690ace2fac356425b853e19ec44e825b085a17ec2fe86210c522fec3388d350d8e2bfa216c42d04b619ec336859b0b2e316431d85690ace159471886ac8c53166c62c85990b2e19ec2fc85fb0bfa1ab441c85a517f6003c42785d90d9600ea310c5fd17f6245a216c42d052114965198d9114bd12de40a8c1b184a307c6c28f331b4a28dc77c8dff128622344408e38885b19ec12d842d0eca188414f889d168a176405481bb0b9e1664314865904f2165c35686cf0d262fec048809d00d61f0c3bc81dd1dbe254c25b83610a4a36ec44b8479102a30941f58d2b1b2a3d0c16c83268a4b3964292840f09162a3c71f452592fe149455a84689cb30c1c4bf84811c6f2a3c4f444b781be08ac25b840d060e0f725a2c7650dda446466049538376227414f867b04b610b43b286210f8618a43bc857b0b2e166432c87a11dbe1ab426886af0d8a1b3c2ec8bfb016a17bc416883b111a0ab441c88b701be083c1158e37092e254a2f7c5d917f602d403584d1090617bc72c8709158e326c64c8b251d1a) (ReplayFast.packedGroup 6 0x2bdc1928bb318d632748bb85b688bf1f0c231445b88be119474842fd80a6023c14f871f052206ec1fc808d0cf6124422d8341067e0b642f78605037e04ac61982cd059220e417e8877081e19844f48dc50d92260c62187d51202141c71788188cc3357c5474605811a19ec62c818700ce18122f7c67b1a420bdc62c445b8922023c1fc808d0cf617ec22d8c59030e19b4033833e88b717ec248815100a6023c14f871f052206ec1fc867b037e3484619815708b600e431d8779119613443dd881b1836307c6c28da5146e251c4ad89011c25116e41b84910e3e2f9c19b8309081a102422f846509122a3c7bc845a891324042ae415180a6023c14f871f052206ec1fc808d0cf6045c19183f1186605441628be7091206ec5f3871f014a0d043ea85430a6214ec76190391ad512263e180a588c606ea047c3f9011a014c33d81bb00d60294654808f02a217f4330866d0f8615ec37a82910b5620cc43c88750bde124424483390d8a0b0c5478d67102b0c142a345ef8e3e225479c8f4889130fe424885ef1222122471b43758f860dd23b7c1c104011d9611c8cde8ec71c8c72d47558bf21fa43374753811a19ec330866f0ce23f54007471392861ade4458df68cc3023433d81511da916ce4b9830c84b730243c5877f1e56302c4a5408d80a619ec0dd88f1011a21c412d88990546198435b80a519521c7c2d946c589220a4419c82c3091227b46e28a9913061a9c6fe4489956e122235bc0530376096c44c8895011a21cc1fc86208cc3014c0dd825b1132225404688730312062c310c491067d17c68928d088bdf0fe4248891113d916ce5a087c314410fc608b83f084b7096c14f442d80a2012c1d9425b854606ec47880530e3e02344978eed0faa0a42046c29100a606ec216889505461c7414f829b011a022423c88f112923bb462e8c5518b61f3c3ea87c91e6629fc6ce8c451bfe276c66e83bd10763242046c25b053e10b402982a30376225404688f10cf606fc33082410ef22fe212dc29b053e10b402982a30e3a06ec44a88f101c2045c12d8c450abb1f54776425b91e2096a292c2df064110b6151808d0a4a0fe42164525853e014c38f81bb11e222644a48eed18b61f546ce8c4510360b94281c791053510b62488cf487c708543a9824c864705741f1819885e70bcc55e8830803f0c9c19482df0842007c609408d811a0a8a04cc8d30fc9023602981bb0132023c44c808d007a003403588f10e3e0a4421687cf0faa1f2465b8c451a9e20ec62e8c5518b636547358d9d196235e440d86b71e562eb45c585630b2a008c16f8322885b026404681bb00a623c438f8cc3011d0266151842d0bfa06ec5d780990bf620e4478805311ba13be14d848f8f222fe2216c29f0546014c38f867b18b206ec12087791d66206a1cec97118890c5e02a805b1c690b964b8830c855f213c133c3e70675096e0dd88dd0f2213445fc8895178505ce0b9863c848318ec458884d107105ce89881ba80a719ec12d81730b36199c62c8241037e099c1ce81bb02e6165c33d825b085a166c62c82410a0618f434987790cce066433185990af60a7c45882791a5e1c0c88c8cc10e9a1da402984d109060a441f585350a8a24e46bf898505ca0abc7218d3722210b9640a8c1b184a30646748f3322223cb410081fd164e01cc6a6405389a2120c41c883b11e211cc236829107d614d42a289391afe261417284ef12860c641898317000a07040a18127055e014c64c8b35158d0c5e26884831e5e3b942478b6101d2367418b44ef89a2120c6298c5b19d236748888317855e2052172c46d08e601cc18e831709dd099e1ce81bb02e6165c33d825b085a166c62c82410a0618f434987790cce06642cc857b11e20a7c172807300fe09e4133847308da0c7418b83eb09df250c6248ee484cf23c44588279107220ec14884d103421c541f584ef03fa070c1338815183633a46c2824b146e25a479742679c76099c12544ef960e36646748c1d049638ec40a42e591e20b9427745038c76170469744ef8f121c540d082910406366460e88150faa0fd462284d11076120c27742e585360fd414882e507d50e762d4817285cb11b4239878b03421c54268848305ca20543aa8c5d12860c64189839d14863cbc61f8d3704950e760e081431cca07ea172cc1b184a33a4799824b0aba07ea120c1730b3631642cc85970af610b412d88f1053e19ec0dd806b01522fec2e485c3016a18ec3bc863d0d261e84458827909a220e441d884b0906090438a81a1052213bc235847308f211b44f68db5130a2a3c3ea839d13f227d440a8ff91ca6307467f883111020b945bc44ef91e2080c5838d9919d2307412588151c7632da120c241052112de633896c870b225c23c83699b2e250a120c29f02e616642cd8c590cf610b42e182790b2e18ec34987a109a218f43bc80a90376120c12d88b11072212c41d8bfb016a1724035857b11e209041578369126a12dc384839d13ee0e121cec525130a279c2a189ec870b0c946338f2b16a627e44fa8f1311020d544a18c531f9a36141bd8a37084625b21b4c839107624e42f742af91e232dc3e787d50f923cac1928de919160b740a1812716da32641d983af146613ec4558a0a8483225c23c8dbb1286314c62e8c5b1b0a3ccc6ce8a33071e1d6440a4173885a))) (q (ReplayFast.packedGroup 6 0xb6c72484ee8b471e3c5ae8b6116be36648268b7f09de2d3430e8e530e2a1c242d1474b86fe2d745b08d9916462d34384902c8dcf2a143738c45230627a46608ab5141e143c6bf436f9f320dba373ca8519f2283c87c4373811e0dcc22bc97512e2359c227cc45150a3a4465c910286e71bd422b8373011e113c02946cd8a9a152c73444d7911e34dc7ff444f82021e3c5428db51ffa11ac55a84930922125c5088089113229241178c3511e2152c4a28c5318ba31546748d231e663654735861904020c9c2de86e7089e01342c6445786e6023c542805309ae115c4d0899f12fe278c68786cd197220e414f87b90e8a3bf4508884f0e63103c365843c8d9b25fc6878a85147a1b3477e4691942235fa22bc08f06e6135c542869108ae41446bf445780a629c422b86cd8f720a7a348ca851886413a26bca8512ea25c44ef8c4509ad0dce0478a8506e625d44b88c45043e135e6b38e90843f25cc4b889751342267c4bf86ad1f3220e445a8a3b081e087c3bb437389da023c26b856b150a41441b9465d985a184a1b9ca851afe33e477e88f10ef23e644f387310a1e0dcc5fc456b950a26844bf86ad1f3235145078efc89af2a143da84d70ad6267c4bf8d45081e3bf40d98a0d1072213442786d913c610f22b5ca850f6a135c8274457950a35fc77e845713d1135e27084d686df351477e408f8fee1ff435688030f86014c14f829b0cba023c66086910d020dbc6198665013a15ac2e846918fee33045428c4514e6460a32ec7f70ffa1ab44b98a8509220fe44f48a8514ee25fc642436f80a61ff43fb86ad12e60a6c3c78803053e1abc3e18a85011e3304215898514ee25fc687836f14da267c3848efd0d9a1d2c4748ccd153e20ec2bd8ffd1c4a1764183840f08d601ac5fd8497016a19741f590128cbb04043dd865d069223dc09386c5020221d412482150d4a394c74584ef0d220aac55541278286049c16e8c9e90eb06746a68cff0bc63fe430c8f3109dd1eee0808b1b163e2c846748749209a3cc45af861920c61eec16d8e031ca6178c35247bb863e416c280875383862b623a5c1010fee1ff435686af10061f0c45088b5116e19b42bd859b060e0f7432e8b1b164233a47988b5f0c3a186444790630e921d2c280846d03860b6c56c474b9ca63fe474d86a50bca33fc2ac8eaf1c06220447e8c3c8e9301cc0a181c105ba2afa33dc4832116158232ec1011ffe19745ec861d0c321a4433d86c58996067c12746918a0211b40e182db09de2b845a48b0d165e049c2d1827104da04fc10a8e8b1a9a01fc0fc467b9ca6163472585a28cbb04047ff8b631d1a365483184551ca6323435285a3140e085430e824917a242545ad81430b191156280846d038611522d1cbb10d4a0854124819d03ee07d45b885608b1b394c74d86a50c7e179488244ef8a0211b40e182db15b50dbe3fb87fd0d5a014c3e18803053e0a6c0478cc102021e3c5428813183630946748d231e663ffc30e854906de38942ec846b086701ac5fd80b5169910ae5428c43156a27aa1b7c10112e62a1436c819b049e130c77e8a6d141a460c474408f8dea022444c878f020208bc4098c351836309460f854d19d2348c7998da51cf63ffc30c860f128a16f472988a510c620c2046c7fd1a05014e04687c300a60a8c37a84ef011d0b4604484791e4a029644f8326811b02940898c33011a19ec2c6429583761f0c3fe87f70d5a16cc6d38df483731f0c33840a5814a0a420bac9750619046e3fe90ca814b0a8c02980a50dea06ec723808e814b0a7c02982a30dea06ec0478899014a1b1402982a30dea0a540058009011e023433d8a8905a210ac3fe811b1196188c2d28668823719ec02982a3052a1b143bc829b011a023c37a800915120b4421581750ffa1b6c35388cb22d2237441c85a3135619c46218e9102ba062427c811a82eb1ff435380090372232c2048433087623740ed817510721d2c2d1836e885702240dd88990d5a1a442d9819b08f22242168c7f70d5617e4507866919f221d42d5411b83762264465863b0076237432e82d1085610c421c811b12551a463bc81bb11321ab42b88691014b1f540524691837616cc3a4894b0db2315453f8690823727cc08d46c580a60a8c37a85030d891bd638f829e8d8b1b1462d8d9d10360a8a362c053037635bc0474295852a0a8c3628791037630cc029808f1132023433d829f0e3e022440d8c1f1cf616f42bd845f0ce11b16619805303760a8c047889911ba1d4c3e1829f0e3e0292348c5b3151206ec4ad897b19a6359c4c28a3b1ce918163fe87f721a60c322f7c1bb0c761de46d445b78e3e02241bacf3910310a5633d829500a606ec047889905461c7c0468c3301120dd4338857b0b6e16f21bac375037516de735913689df06ec244c89908c50bf638c81a1040505463f88a8d0e69042647b8942811f0a6c15183f9011a19ec047815105fa057469085ef0226042466a883512450bf617e84890376014c44a8291053e181427744898376014c047829f05221c7c17e88950912023433d86c518f625243e787c918aa316c7358a7f1b3a206c1de8dbd15ee2ea45d98c6b19ee237441c88570d2216dc66381bf1086158c0088c328d8b06ec029829f05220bf4302c8fd0e3e2254244846312961f3c3e48c5518b639ac53f8d9d077a) (q (ReplayFast.packedGroup 6 0xd520f2c1e5043521ee77e88b314490ff6478890108b5089e390881b183e36946128d95112e020c23c83fd12920e9c19341b5805e24046dc4057836a2a5c6da82a10546021414e829301262a5c2358541092214ec55a85311dfa12f4508821700ae288c7bb8af31eae413462d8327128a0b6461141b5952e2ee41498057053a0a8c04982a1042e2a5c04181b5061a06147ab8c5b128a23c4215899f12fe0dac6878efd040e284455a8b52836b0a8c1508083042e0a4c02b829d01262a5c0c28f5718b6251447f867d175e1b647fe8e99005206d202bc2a3024a2a5c522805713ce36d450a8541092214ec55a84810a62226477e84bd142e284443d8a23136a21dc1ea4057824a291414e82a30542089c44c8056844f25cc51d8a471ffa2a5c2488dc516f61ab44108a2307ca40f48104057952e04945228973175e28ec523884b1ffa015c3568bbd13c2089c410cd670fd62902113c2a3053a04944e68aef1c9a04ec1508a231efa076481e857b0bb6151c2e785d507c21a1c41087c111d21ddc41b8227081a26d25dec29d0546024c15081251b8a15042488ab50a622264041891f030a288c5778e4d175e076455585db0af6173c2ea88210f821ddc12a84bb198a22c41ec4baf997a2e9e33e882880af0494522829d0546024c1508a970d4e285451d8b7b1b8a124424085311132020c48f818515de393402b857b1556165a02bc5cf0baa2084380805703b52dee51d8a4710961aac7fe8125134226944d186fb13c2288c1b58839081e022c81e88b7113213042ea87c1045128561508a9713ce36d461089a10dee1bec2a0853b156a14c444c8a231052175477e84bd0cfa1f0450a82551989291654b8a450f5220944f38c210df622642e74b79925e288c4994b5d8fee434a292c325192231c4154852513392d4e4b88db49693177c30c4b459036060c3888b2da1623caa587ca2305152c3619c834108ca3e6a168c89b05a123be12481a1049a10745bd48eb91de20d4475490f905e243a14ac2950fe1216e42d81ba95ff024c5ed4afd81263ba224ec6a109391a6e33a869a93df25d44f7489d881a2272572ca8f23192b6e34391168e6b19dc39a468d8cee1a322b9ca85188d0186030857286672a1419940a18d5602823b3c76717e1221e2048886870f210c1c349c5952e2712546ca8d21892b6654690cc95ab19d46b94ad1a16e1fc2551cbe315452b363438d2c94f7284453d430b80160c2a563c9031a9d0e7e3ca839e957f2a2457e49b1950a26c255cc7d51c0128fe2688a3e955704ec7be4a9f8dde3e3248fca8d123d17ce2f9892c94e3020c7584a618e3a438a503c8971ebd280e3e8907a920f04f44834a01827a40624ffc3e519250c165628304939b024c7b849af8d5626ba4a9c10712a5264e5448c428eab19dc3aa44d989b244824b5c935177925a62468ba683a70f846ac40c5818a074a49cc8531399224e2a688930b7d24ae43b89e886170c2c21a88c692530d641ec437392020dca469c78f1b7d22be10a826c8213226408487f51a9e23f4757489d9cf240241ec48919ad6213c16a48799422255a43ac76b1afd21b66d889468f77220447d89488f731dac6e2477393d21dae4cf836a8e972a1477e432b8f220caa373c78f1b7102e6127824b0172086a2d1c98513d9115e127824d018e35321cfc54b0e320684587437391e223fc34483d686d7237c6e442d3953227a469f8461136a20dc41988e8840f3bf445988e883233794687418b80a624044a38c5b1b3a309c3c7829a814f1f5405340cb82ba24b41f583da814f24045309076811f023c22b8373011e1b9c4bf80a7141e28446608ffd081d029e04783730dce25fc4d08a8506de029c7618a4909f2146c1038d2b114222d41b9808f0d0219bc619809d002204ac334859b0af6014c3c7829f0202135c208899f130a3ff43b98cc10e9a032c0c586190bee2f245e784070a32071c16d8e8909dd062e5ec8bd116c611543a4905b1dc9032e340866f0256014c080878f04220d1c0c580cb17b218620c5c05302021e3c26b86810cde04ac1a3819104220014619801103160eac57282db055a347c1cf8b610f9e2c8c59f858c831708440028b6716da2dac6748b2f09de062a0c8c211000a1ed41d88b6716da33a45668b2f03172cfc482858c814f014c542808f06e61b9c4d0897f06de04043c78d0f1dfa261434088f1188a24a449a8a6f1076213442780a70b461ef46da85470d5a1c0c148819103160fe40c9874d0ed61d9c26b85d30af6166c3a580b500060d1c09f836b001e130401d840f033610441698ad10bce2dac70183ae8e9704043c7874b06860d2426080df081e003c208843d0022066c5688f311b4a18644a285f711023f4a3a5c4d7024e1ed482d837d16ba2d846cc8b231b3a204c3e78d4d205a092484f84cb00fe3cba2d1ca85011e0dcc37389a112fe0dbc62286811a1e21340538935107629bc478805302021e3c77e898508d6278c55a84910b9e34bc24b857b00d62fec14880b50b461ab4357874b20c61ee428081c305b613bc3da8ae11e620d0c1a48b2f0c32130449e820f04d91ee67298bb10f720aac82d85610e922f4430e47b986fa0d247018831063e2204436474b9f9a35a22d1c49702021e3c3a6876b09820d0c093874b09961ed482d837d16c22c8c2d147b58a02) (ReplayFast.packedGroup 6 0x25747578e9b0426128c137428d957a2d5c10483b500a20bc2104c0c906a506b63ea8c31035a23fc0294015802a0a7a102c90f1a522f342c941ad8f1e36a2084c8d3010f014c03dc7d312063bb2012c7d31dd9005610481ad1532124c0848205051a0a840928297012600543a0855b183e369403d802509d60f842a38ffd207901ee084828d0542049414b8093002a08141048493035a1d042ad8c251de2273454c8185010e2d4c03d8181026604b47458bb1183e369460d8d231a562b9422786050fee1fd4356861d0d5e15822adca99184e205c69587c30fa62d4c22741ad8412124c0848205051a0a840928297012600543a08489184e205c40d8d1b1a562a3c3e187cf196e3b0c4f9855b193606b48c8455b81263bc459281810ab6097c5be8f2a8913024c60d8c25183e348c7788da5030206143fa807b1ad2251c14a8619129622945db4295983e36940498c251de206040c2894711e2021c035812b139a306c7e68675122e19b4337859904f20094268829506360e0a104c205051a0a8409282970126005444b894b18ba316c7788d9d0ab60de2084c28d024a0a5c049801510123d5c62d9197021106f676585d082130a341508125052e024c4048f5718b6373c60f82091446005424981bd091218040ba8df51a3633743e7810921861c12084cf2b15ee04243934705812620246e78c1f1bea1f4c3e18cdd1eae316c5788d230d5e1c4435688ed190a251a300c493051a0a840928297012620247ab8c5b1b9e307c5778d8f0412288c10280151ace18046fa8d1b0fea1d043e187cf1a22251c4788c9d152a42a47e283248c0312240de88e2891306f4249828d0542049414b809310123d5c62d8dcf183e2bc469182091446081400a855309121dcc50889710f721c0c4ef8ab91025154e6fa8d1b19ba1fd44a387cf193a2bec19244899fb626c20dec493051a0a840928297012620246e78c1f15de36cc7078af11a463f346748209144604e41028015037a0ffc24486190c3a418c2a9854709f2143c6b389750c021c14124863f042230a45f188130e0626c2614c34911ee0ec25f1c7d30bee24f45cb85550aae32747624705846a09bc3e487cf1c9d18067e68ce9049e0e0c0cd82a70879154e7e6828d052e024c00a9063040a33a47ff84c31a1e093c61e843f0d7e4192244c28d0542049414b8093002a0ffc102880915e233a47ff81bd0926373c60f8aef1c9a36cc7e68209144604e466a85470986343c6148b092222422c21f881b0fa6240c2a9864f0ca20d2469486dd171a06a2102c28d052e024c00a82a1024a1e3c3c8860109262a64382820514460ffc66a830d08d3291c2a34205852e0a843c7879111ba33dc41c87050c020a340498015024a2f8c10284691a5605d42d98d3b0d5a343c199446981261f54012848918ba3bc44e6818500d6021c33a83018b32175a102c29705421e3c3c888dd19ee20e43008a99092610342888301134e11a41028ce493bb0b94186897f1a7627725f1c28d05420a5c0498015024a1dfc3c586db1e56156c7ab8c5b0e0a18040128ae48e0b0a8419582968dc340f42a3460185420a5c3c5877f051a04940498015112e252c62e8c5b1de236742ad87071e55156e0c0818500f60ee21bcc707102e206c3e4905e846f084c12340258faa024c3fa85a71abe2e245ba8d091d5e2d445d48be3025a35a403d82ab030a18045788aef1b9e3f347078c1f184e1e3c3bf878b1e561c14370855b004a08dc121826d06f213fc1aa4be39abe1fd42d38b8916a23abc3ea809303022bc45778dcf1f9a383c60f8c2714fa1dfc3c58f2b0dc209c413584ff0a0a084411e835517c63a6a6b4c133025a33fa104ca23012604945448a8f0f220822037cd690f123dcc3be83251d163cac5f6806f1eb230126b4c7d5184e462c60f8be999fe2fa26afc8811a15356633a8b4086431364153884f064234ec16c88d89a6f26144c94af98fa6240c6dc479b95f21e6a696cb7904f1340e095918507b533f63838d7499bf1f0c3e985f90cea18ec2e08567188a1ce266ac1751acd1d0e748897f1ab5122638184890e85035e1ed80d707a9334e49686709967159431d4cb191fe328e8a289cc993f03e46014c9396f20daa646c13719f9321647889031fed31ee3c88e44968b24046188949200a1f1c3e68c5d18b603bc7788d9d1689052e0038e8b19fe2bac4188c9d11f6052a624c6e31e55311e0af835907a501f603e80230b7d310e071901c987f23fc6c14c3d804603c41c149219a46361430c8f09145a22a449047418e061d043a18087197530ee0618ebc985f22a45044c2381de42c20dac78f18461f1c0da4c2d98ba251a258c4b10309308e609802e9843343c52388cb11ba27a44d3883898271e3c07b8b2d9202251c6298c5d18b6348c7788d9d0c3a06140c0881b102e006435987cd16592fc63c78e4497d71f4409e8e5c913b0d5c44e4be99b4a2fb2286c50d1202240c5448a1110062a525f1c2a906f12046641881097b70d245054bcf8fa223fc8c34bc38cf218ea5decd231b0a1874516895d0ac11ad6268878f102e1ad460d8c1f19d23f346c28da5049e0e0c21087b088df373c60f846e977317742f08cfc96f73a847ac8d4e8ca7176432985d4952b23c44808ec2948b1e443c781bb11c62eac1ff802e944b3c8462e4a15952a)))) (q (q (ReplayFast.packedGroup 6 0x33a46c284551e3e28fc4c88a0a806700cc3c680d316c22d7c6ce8c971a36206c0a4812881a723f447b878d01da034c64b8c991b4a36743fa881b01ff052468440ed91fa23dc01986a31a36309460f8c191b4a1fd47578d0918de2e544cb858f08aa1d24076900b20cd03b607f80ed19fd034e47e88f700661e340948b970292206c6df8c1b111a348c7578c8918ca0bc4069896d0d7a187430980ed0bed034e20180d282931c543848324825323dc3c68c8b193a0bc43fa89651086314c62d8d231b3a1874309881701da24f2069c2a9099a28cc5ed837a806724043ea8da0801b0a6c1fc80a90d0200cc619819900a6024409480d101a602d41488125054600340a484910c422f9417c8de5054e41040ab88550af220e44968d550d4e1aa44038bc682af014c048878f02021a0465585d90e0633043a6815709a2337460d8c2516c633a41c08fff07ee3aea0abc08f1532431a0a4c1250f1e040400a87211036306c6128c1f183230746748d231e663a346d28a7f1ffe187430c8549195617642e987470af6166435781570392067c0a4856117522ec45c98df10a46071c4df8b4d007e41a46de87cf131a2c9a0a4c82d107622244218839125a25040a48bc683933ffc00a8721049e18fc2688f2d03fa11ac4df833f13fe0c943ea8cfa82af04047ff8001033a3ad400c84cb040607ec23881c50b190036029809107f21a04054803318660a4409281990252034c05a800d05461e3c080801502ae1c840848bf110362224478890111ee327460d866f0fee1ff45cb8b9319d2348c356861d0c321abc2b085f70317067431f4157892218845f29041006e27b44f487030cc100de2328877061100ce05483f901221a0402980150012004401b8033007200c4690819905220a8c2ec85d31a821c0c2cc86670cca055c31086610612062c22d41578e061e3c080874702122fc440d86af1112327488f8c1a820f1c840844033812200dc01982a281bf3e3c2cc85d2806700541fc80a917ca014c048868101be057469082910066041a0a4c72113b6274423888611ca6313c41889150aaa201c3a68c78820f04043c7801517ca1c8440d8c1b1a4618642ed8cab0c3a307453f8c1f1b4a00440059165068217642bd846b0a76150c679874722321abc364810718ae25044ed89d910c2210c88e410782021e3c390881b1836348c30c861d1b0a3064444887d0ac22ea45ba85e31152179c6de81c9147e1f3c77e8b271312284206fc009045502463408053002a0fd4148829b0546049404880df020e05240cc8c3302ae08a4162822b86763e3c41b859910e600b43638a9f0e8d08a600a805305360a8c14881250122063e3c78dc282931e3c3908dc10151041e15180530d02024400a8187031e041a06fc2a300a60a6c3c786810522024400a8721103630947468f331832057406f8323020f041c8b3811081bf057439080530f1e01ac0c780a917f611e405a83591e4a08041018b4d0382067424b82131a9a001c3a687c915d608ac0a480df04de176c2518b5a81230fd4114815d07da063c5fd809d01220d6405482cf125a0f5c1ec85370a6240f4288830b12560c1a167c35907ea0b3c448853f0e4d0b3e27182cf118d1c9e1ac815d07ea40f444883d31ce214ec232872710a627a2393c35902ba0fd4463853f1ce214b41e983d908ca24b442589e887db08a40ae868105220a8c029829b0f1e0c8c07081110b36175c2e98cc10a92410c49a8d27184d08a61fa868100a608a41f680a90ee60d041628c331fda243c0cc43ed84520fd414881250546014c14d878f002a1c9c54783ed0e8220ec4768703198236fc66e87f71102306c60f8ce91b0a369460489471d5e23c43ec474187ea0a4409282a300a60a6c39383ed151e08a43c78015188a1d043818cc11b7e33743fb8881111a306c60f8ce91b0a36946048eaf0fb3254c4f489850fb2084c264824b0342100c3d8495392b6277c51689f319f11d061fa83ed151e1a041488125072e36d429687411acd243e2cd811091db08a41fa8291024a1c9c54783971b6a25e46b3477381520b1c1a04397951e0e5a114c3f50522049429d822909210b5662289e71cea260c3698a1b21be173a114c72707da1a0411485310ee508a61f68a8f0d02151c55a848b045223b466089e30fee28746bf422985360a440298c4511ca0d7c45984c11d861dc4114800b05aa254a476c84f109a254c5fd85d88fb3322460d8c2519d2361422a8e9b099e067c519824b0f730854505477385462a3c029829b0f1e0a4400a85471ace10443a08db513d21c0c4c28dbf103622044468c1b184a307c6748d8508aa369460487111d5e394c6328213099228dc7d1824a8e83014c4bc84e50872311447288b5116622dc6068d6b0d5a061c3fb866e87db2a3c275836b133e24bc4c98ab507da44ca393c05312020a4414d82a30faa1b9a388c881111a20c224fc3b3093e0eba292d14522ad100629284011921081662e8c51159e3934328864f0ea22bdc7958bb3171a0812382c71f1985180644b8c60893b257c24e434d802a1c7c510812485b713ec1a682db08da394a27dc4fb1a0d0b6e1948327055a0aac16d8ec50ab713ec729434d88e60d32249c5dd0fb2193a1a9c7d3230d0bc65168a37098e282a150c7df1d550a7e454875d1d010a5e51b8a3312c2) (q (ReplayFast.packedGroup 6 0x175c2ec85ad0d4e15e216bc3ef0ee602a41a0833f05860b1417c903d1372378441c42bd8e061c8438f8039036a0fbc15e82c5058e0c8c16b80a9067e21dc2328037136a019c35390e90baa15e434542d7864600e415e82c30e061c840da88d5019e23fc3e883ef0216368416b870b067d0c8e01c82bd058e0b0c38187210e3e06d406783ef1b8a27b454c89830d4e1b4c19182d701510c8e19f913d0ba90b5e511806b0b3a2faa15ec7030e421c7c01c81b5019e0fbc5f2833900d602a404b8a23006e2fac6e2859d153106d61f78a8f072e37146958d67133e0b0c58640cf80720fbc38f80cf06820b0c04888d5067e02cc020810b0e060a240da81ef8cea0af2059c2c7058a0b0c81e892d013e0f14059410b80720fbc3908703153213ac2a381c9144640f2067c0390e3e02441f7872111aa1c0c48c810b019e2a6415281c8819f1c0c39088d50e3e00e404889190146042c1f781ef06b2058c04f8339231e0be46f28e711ad6033c16b8517110a14ac42589ed0dfe26d216bc03911aa1c7c0488919054a042a0f7c71f0e42010430681b50b8a19d47068d58836b24043c88da101ee1f1c596410b81b6010414440db821613a41f7835902c6027c6b540398e3e1c8446a87150e121c0c06d81b507ca0c8c01c806b12322eac05a81ef1222300419c89ed151e0a9c21b82d709660fb433a44b382c6173c42a892d0aea0f5a16bc16300d6171c2cb85990b8626d425d84bf08c22bc41e98fcd119107be38f8039123202d4381872101b606d419188d500d62eac38a870905f237946ad82d712b6115421b81ef0b8e165c2e184bb15e2373c7ab8d85183e316c4a3810d0f1a3d1c5288a2c821b043425944bf81c203e425944bb830a14bc07084b38bfa1a4c31d4437886e452a22aca8f03c110de62e8c5b1de236740c28183076203c464641ef9bca356c17c832307ca058c0f78dc5151e10dc3e18455107224b4301866d1e2219d222ac16312f22144207903d0b9e0d8432a83d883df0be41f289a90a8e078481e83b7110e07bc41c42d791aa2eac38f87210e0627b46da8a8f076e26d437d82d7086f058c6ac83ed8f1a34043ea828883df20d40f742d791fe251c62e8ef1030604ec14441ef925a058c30186728073235438187210e3e036c0da832307ca0d0419f82f91bca0bdc1f689ed1b6a2a3c4da86a70df6175c2ea885500720b5c2bc8437086219d431686310fa22f3c47f8253128e0a241078c5d02763bc4746818303de09aa1f6d0410872214c01c840f207a260c41c85d50d4e0d8c2d6892d0ca60f62191c3e5015200341a0833f05f2379417b8323208210e4429803913063b1c2ea432393da36d454789b50d4e1bec2eb85d522821a2a0dac0db11aa0c8c481894718b6367462e8ef1036a1c5438483b11e560ddc14843b18f8a1df440b4323836a235406d871f0e421c54384800d06462a3c480894718ba316c7788d9d06ee3cac3be8ff286ef115407280f1216237a403681828647235438a87090e421c0c6da895b0646203c1f689010f8e251c7958c5318ba36147788acf146e28b452a845501e20ddc85883b088ab06140c0807921610fb646b82890eb21d6c07a84d1146a345c12643239b6a256c1448df50f2213446f7430b90960bc64c188390da60fb20dac8d501b61c7c39087150e121c0c1858a8f1b8a36d44cf895b0646003409c8367036a302427c8d6714ee28f428789791c7e20e43a685ff02923cac645815315e22bbc6c28e0f05e21de44078fb90eed06d638f80db0646003409c88d506161c843818a8f1b8a267c6da81b50d5232bc71286d31c7e20e450d8c451d861f0c78c83ed01f23c6a1f6c675174a17ec2cd8bc286cf1c543848c5d18b63bc46ce81531a363caa191c8d50e2a1c24481835315f2251c14d877d18ba3cac77881528617010448087d5230e0a6a0dac8d50e3e1c543848721130a029c54789a1133e1ab43a681491e5606d44a38c5d1de2054c14d8353001906d64788903193a1fdc41d8ec3143220e20a9c809180a21a40728ae281b71c7c39088d50e062a647fe87bd16a6022c6e28c0707f2036c0208d6712fe26844cf8d0f0d5a20e4458833281b7022c60383f9153237143de8ffd16a60e447b7828901ea08ac0da8229059e036c6108a990f7a37147fe8b5307223dbc167867504ea054c672883911622e0a06dc4bb01b60d9a167cfb10cea0b3c35687a1097d0b3e2cb86ff005a18320a9c4c102a6088c48c8bf484573ff47b78a99072237144bf89a1133e26c468786ad1072088c259833284533e847ab8c5b1d0907267fe84eb1ede151a0abc7d11e8d04a643283330d59041e60b87750c3903b65d4856080e301c485d40d39ba23e82019c091001a049400a829b00a604043cc84d1006603b40698c5319d23f346918d851e3e3ffc888837f1c6628fc1fb88ab0c360d5433d8b9316a903b6019815d07d6024400681250536014c080868105461ad43e187d5196e19c48098a8f0b32166c22d830681a7465c00640338122003414d8053024a04040198b611f9a2dfc6ce8c5305461e642a9403381220034092829b00a6005406982a30066225c0834033820200cc35a8bf10f920522069c125053600340488053002a13440808383055a423c684879909ae402c7fc8c8b193a2204080879909ae13444a18c5318ba) (ReplayFast.packedGroup 6 0x5565d58288821b235438f87150e121c843c680cb0536056c34084d102021ad43e1810d18a6251c478866f0bb618645ec8f3116c6325c80587b0821b04046748fcd1a46093430e875b1e4619ea065c78d010603e42978d0118062bc47ab8881111a348c62d8619128e029e452875701fd018601c88d500121c7c38a87090e421c0c05380cb021a2a3c6e28db5133e26844ad81550066020c5d5806101f214bc3c68c0315e222044468d231b0a186414f8a2c82ab04343908703151e37144d0899f1b6a029c69580cb00722354004871f0fa6072414d815502021ad20e4c7d3010604ec0c18e5d1eae1df462d81490fea251c0c6c8fb11ea34220aac3eb0d16151c7f484350ace42f2086c8d50196002401c8709021a2f3c47f894718ba316c7788d9d184e3dcc548829a821b055406580a7001200e446a871f0e421c0c01983cb031a020c5d58675021a27b403085970bae173c3e083c50ace24b47c4883880c319d434982230b3619e4030884b125a20e417885fb086a10ec272866f1f82094a086c67503921a4c4da840d08c21194111859b0cf201841678835109a043431d836d0cb60f72167c92d107222dc1ee42238cea2e942eb85cf0d5a1f041e28567125a410a0e4c6750dee1bec2eb85cf0f820f142b38cd282ab23540658009014e00e438f87210e0637146da812901062eac304810b0cea05542048979125a06344da88390dee1bec7da418d8e3e020c08586750e060fb418041558cea05540c689830d4e2e942cc89b4831b20cc4288323136905564d389a30d260c2a094c2770065032e053800911aa1c7c390870315323ff43de8b531b8a40f409481c907d6151c68784671346269c23280cb117a06344dc81550b5a00b20e4c7030e4204a43ea88d50072020c0e486ad134a20e445088cb01f23404601877b1102223407f41c981061c54384874d02923cac6028f57032f316c5f64129a07a34ec4d08128814f002401c88d50e421c0c0e48a991ffa029c02083ff1362359c26e8546814f1c0c39080390012072454c8dc5130a235438f80a703272a646e28b530f7a3ff44d88d67133e268404784dd0a8e20e40cb81931fd2175c89488ca8393235438f81c900660a6c481835283930d9c8ab8dd1072d002601c88d50e3e1c8400481c9151e2a641118043012209de5e7829a8447235414884b30511072601c88d500121c7c39087031b8a0cac04182771202010414484b31ffa1ef40e48b531ede0e445228beb06d633944d286ad04460b3c25bc94701ee289213bc0390e061c8438487150e3e2354004832b010636d46e2897f133e268425b828904561e4413b883512f225dc20786ad092e1d343fd8a1d0d4a2bdc7958a491bb230441cd87e7102e397460d8135025e42c46748d4d043603bc124427791aa00e400487030e42371438f832b096e0a2411587910a3625fc73889a1133e020c6da8839114214fc35484e51c7e286c8958277152a2924622813d030639747ab87c518b605243fa8bb7129114fe35687fb143222c476145039102270a115c7bd16a608aa25bc721133e455c6e78f57183e316c1b583978fea346c0a4917e86570fd404882910536240c19583971ace0d4c4f8432b920637144c285071cc232946ce832b184d12ce48087150e12020c25987c71e56251c62e8ef1030a308c0c144b39202461a004c7030e4214ac46a871f0012024419780390e2a1c2414884b70a06462447f87d10e2a1c243908703184e306c60f8c191b0a36946c784b3128112de47f87d10f1a055c60d8c1f183236146d28d8f12822204259c88d1e2628b452f895b0b45002638187210a560cbc01c88d50e3e1c543848083096600240f784b70512042e3ea878d02163d1a295c3e11a560e5a085d18b1b4239746128c1f11f223cc08544b78f1a03dc0c28c0315e2373c440888d1b0a307c7898a2d146637d42679125096d12ce3048bcf051112263c884891be90fb6041871f0e06182415ec833106e1f0449686750b3200b42e783c5015a410c33880590b5d002646a80390f82020c3818721065e1c7c00482bd04f20fb428b8609125a19d42cc8ad5078a19b21f6c279065e0f841f684b2897724b434243ed8b420f14304892d0cea0fb2259c289179e24b40b58675086f16641f6cad50cd90f1612a8bfd0cea173a197c3e115323ff427586e0857b020c1f0878d11ca14ac450835b00aa1f546138da1231639746128c1f11f2042e0968ef11b4a45743fa8e7280ab3ecc44240098072020c46a83e10e421c0c41a8833109e237c42588e1109a27b46da80cf0012118402a88f111fe0f6c342812b176a060a02ac9471b4231743ea8912801300e4381872113da033c3e088d50e3e39c44da86a70d561bdc37d86070b9e1a64085800900aa19cc0e988f1081e368421e87d5036e0a22085ce71015a426401484d9087a103a067c059212d00e646a871f0e421c0c01c83ef036a033c15e82d7021620cc1638339231e1a64425884d13da3fa4191c6fb0b9d042e15e80390e3e1c0c46a8721036a033c191891906b2028c16b83ef065e0ce4161903d02160f4c7a180d51d96057c1e282a50a5609e443789ed0dae260c3678252878b0a94274432f86b201ac1f7832f231e0be46f28e7106d614ac6b581571402408a191c2d707de0d0419f82c5058e463c17c82f70d32))) (q (q (ReplayFast.packedGroup 6 0x1c0c46781490ace019a0a4c839133e0b52033c6750b8a173a02cc0590e4200242488051010604f40c188d51eae316c74280598e42002424580551ace013c0c5879111aa03b45628061092201440418ab50e3e1c543818357054a0164095816b04ea060c72e87c509822bc47ab814913e6361462d8c67145a28cc3fa841f12d901661ab83e103a622746aa806700b2159c2ea4055831603b40308721001212440288083009e2354259830b156a0d5c1f0879100aa09e45e78932831703b403088e281db0184390800909220144041804f156a122c46a871f07762eac5478d6714220c344f08d7f054a02763fd8c6c80c31c84004849100a2020c46a804f156a125c235871f0e2a1c24381878f01ee06145788af319d23f34691904d013a0184831861d0c322dc40658ff9019e0b8c68440cf915a178c1be8dbd055603b2065cb93064a062c2b0406181ee06146e78c1f0f1e12dc47880a7184e0182053cab514221dac180409d8e42002424888d500a2020c02780f7030a3d5c62d8dcf183e2bc4691878f1bea1fd44a58619128e22040534051809e1c84004849111aa1c7c38a87090e060a4406587d300a21e446fa8c1b183e348c6d280cf032a02720cbc35707ea23c446c805f060e20dc41988e4832b251c3fa88fb11ea3b245ba86190c262ea407e8560819f013c14880cb0fa623540288df5183e369460d8d8519d21e4439087150e1213448c38bcf1b6228cc3d886d1033e092a04ec68b156a122c2488ac507ea045c0678891001602744678d34819f1a2c0ca4051819e0144471419586be0d745fd8d3480a3033c39080090902343c54c80cb0522013c55a848b0922235438f87150e121c0c3c7805117ba39346918c511832309c6b38a11032e21d407d88df06d639dc539887110ae22348a388db1d9206546c38612832f40f454c810d942203ec083c8df1a750146027878f019e1c8400484811a1e2a6414880cb0fa62ad4245849108d6235438a8709020e03f40378d67142203ec46f836b11e234ec42b81470c9e19447648bb900a222340398368820f013c3c780cf0e4200242408d0f01960a4455a849108d6235438f87150e120434691861d0c32305c2f08f2b032e041c764807f004623ec4408fd6832f1f4c44685591bd23cb40a2807316e22d0c5a5904d1c1e367462a827104d6309c73b84f9041e2844775410d809e1e3c0678721001212046878a990522032c3e98ab50916124446a87150e12306c6298c271ace284407d88f111be0dac4a28d3b10ae22340a3823281d30dec314837c819f1c84004848b0522032c54c84811a1e033c6b38ab5142203ec47888d50fa6013c38f87150e1203a46dc40fb9d860ccc87a880481d32ad450884910902343c3e987790f1e1d2c17289e1119620e44c988f1126204344a340cf8196235447f87210012124414887d3009e2ad424b87150e12251c6298c5d18a2316c7e68e8d1b1e36746138c830efe052479580cf01d203ec11d8f2d1bd2051413540cf9916418c7298f01038629941368a09047a32fa065c291009e1c840048ab5092e124446a871f0e2a1c24048805300661e3c080808f184e1f5460d8c25183e06b43738fcd1d1a3694440888d11e6418c5f68eaf1d360c940e18505115d013e0048543009d01be47f8d50809f0a2414d804f0faa2354390800909221c7c3818083008601bc0658609019e237433a88cb1072166415e85d6819f1c840048491010623542978d010ef63d5c0a481968197013c03787210012122c46a8043207a124404184811ab62ad423583e106561824649406f8e42002424588d5008640f424880830902356c55a846b0216182403783e11a5a0caa037c7210012124404188d50e1201bc0c28dcf1eae307c62d8d1b02922fb2037c0e501e201ba027c7210012122c6b384811ab62ad424888d50e3e1c5438487030536020c0658a11019e23c48c2818304462bbc5798f571a7631147078db31c9a413462d87d30c9e19440e482b10982083c135804f1cee220444685931cda2ecc2f48af68563125c1a184b5075e140416f82dd0b262ecc57b8eef0bd20ac45bb41c993c20722111c971230607264d0836e819f2ad4508848b1ace120418090f513c20dba065c7210012124414d808311aa15042458d670902356c55a846b0e3e1c54384870306460b8406581c90cea24d41118183180a04ac6818f2b07b21d341b08363097a42bc73a82bd019d088e46a87210012124419181c9126a1c7c06586750916359c55a84810e06373c7ab8c1f18b6346c3fa894b0292220468488a106ce0d8425e8d351cea303452482bd019e088c332901286cf24d433a8d3107b2017c0b18307057a34d2170c32b11e24614170432b86ae23641ec805f05b204ac81981831ad644ec5794323a2ae373c7ab8c1f18b60e5a185c7d509110c0654c9057085504360a3820481ff192432880c30be90186480802e80731e3c07b8f36801300e446a871f0e421c0c004806101fe2a64115828907760a4207fc03911aa00243908703021a0c042688791179e2a3c6da895b146e325c64c8da51b3a1fd44a383b111f623d407f430180c20a22178c9170bf217ec56a82cf80a6165c2cc859b0b861a4c3568839015a212c014c0290db1056e33a8fb10aca1ecc5d286590c75043603088d5001200e408680530106) (ReplayFast.packedGroup 6 0x2fe0fd8203088a1e4425880470492093c05f84c9099e09f46d68b030d460752159c09304ae0922158c19f082a080a10cccd5042b18140c7c2e5089d029e82986bf1bcd0296041809302f500f6480890311e200541d3814b011e1fc41518083012604e40bd8af115e6348c6cc904d1cd60294053803d0f32186430e85db0a92063c33e873d0cde19a42cd8f9f02d9063e0a58903074e023c1518093014a0054041813902f62bc46748af31b32413473580a7007a1e642328d230c3a186457788fd11ee2264784854f106232740c785b1032b37fc3078e52831f1d242de8e8b0e1a179456e403d9202240c3f8801511e219dc0b8803d10522b642988a8c82e319dc5f9863d0ece3a5a053c0a5002a240c480814b011e0a8c0418093027205ec5798a7f209a36645778e0f15e233a447e88f708f2225c7b68f25064e0ca41d282dd014e1e1410a8f1f08ca09a412484cf1c0607ac1cc40a781323a5415940a5802a23c44818901074e052c04782a30106024c09c817b15e639ac8268d990fe202943d58677105200f45f989bb0e52283c2fc8cf914f219a42cc89b6807b1c0c4818677010624043f888f711e222642df85bd0af619a448d85fd0bf205b46a3803d08f22dc416840a5829623c44818901074e023c15180930fe2005447b80a502e22264053899f12fe268468787a9031e1ab44b98aa9142228f41b583ff2265063e507882112ea2aa20b8c3a70296023c48189010546024c05287f102e21cf44d0843a82e30e9c0a5808f0546024c0528985002a020c09c817b15e629fc8268d9908f2225c792832902e21c0c4dd8dff0406275c3a681a1108a32420b8c9030cfa24043f888f10876165c5ff82191235029600a8083027205ec5798e6b209a366448089030fe223dc4788cf91d2228345078d67014a05c444b80a70cfa10ec2cb8cc882e325d421540a7810604e40bd8af31cd6366439184791e4a3c5c4498dcb113d029647b89030e06351c4dd8479112e3c944498dcb0149023e0a58015120600240ca80530f1e023c7238032811f065400a80090296240448180a709f205c40478897021105c6481819500a61e3c00a8009029623f447b8091113202240c7881311821f243668c350cba16fc07e80eb178a39ec49e85f71b2a0e7c3608bc920da21140b88518831f022444c88fd11ee240c6128c1f1d1a365473d8397112616f48368c9d000a04fc5ca89050b29029e4818195074e2404478818f011e0ac427583f51326151c4f180a6831f240c0ca8053031e0052158c08f156a13ac1fa8546848b284489942279202240c3fb8a0f1529065600a80090296455c6e78c1f010604e404988f71ba60ef43e487cf064a140c601414b874e0054480890311e2146c4018a951d2227cc4c28291052600241588a0f0316225c0a5418b9202240c401851b0a1a23c4748844f156a25fc687854707fe237a0a5c0831202240c0a5878f0efe1e2c0c5881911ae1b6c37286ad0b6611e470d89d88317020c60d8c251de23ccc6ca8185030637fc0ca80e301de091411d83a9074604d42368cff09563fe20a5c0831202240c4018227103637540c5844f184a0c3441d8ef122ba052a158c015074e240428d829300120a444818803152a27cc66e87910562118464e43a7802a24045498a89151e00243c88dc0832b06140c180ef074e06540a544678fea251c64e84670539122664e84678512005404181391eb63744027c015009e346c6e98edb1ba9119626482130499118600a808300121e4466e8dd5184a04bc09a8ef119fe03bc230414b993a23dc6b4812f026a052a230c181030a04bc09a873a88771ea45d344359806252c6df846301ca317462a87891de239ac72f85bd0e9e312220fcce91f9a091c1c1819d057d105e687897f0a2a35fa1ceca8513d20e7467c44138fbe193a206d12306810a1e511828680e343b41b38181030a04bc03844099f9e003a1f6c7e319d90f7648083e71a910f162098417078a0f7414e82a301ee093c5918c991c410f7600a83c50012206c6788e2087970e0c82c8180878b1e343cc829c876304ac0c0815c872f02048a843918376002477688ff00a6206460e8a7f183e39ec6128ef1010a16f47c28e5f1a3a061405b801d1dfd0e263b589e686db39d402f83d5133e25fc1834369881e338c8ad436781e6457a1b0c2f7012e0cfa1afc8f5128d0d76424901e8647379426f431f8a3e0bd2185c11112aa0bdc1c483d286030b7c0c2818100f204c467f42e3906223ec4a3414d8022004c0c1868b015205341f842e1858e34ea081cae902060b7c7454221858a088216fc06d1cc50b5647d88f51d5d0af65788f571b0a316c5168a331296107c60742b19836307c6c28da5145a20f44a542ab85f20daa13ac8df125908ce4bf84850ae5088e6228a8518190876604894b128e23f442f420f87be05a417b833f0676338c1638357125a0f5a0e4cce3136106b644088fd129106561938841063d062e4ba89710a42113a0a4c6390bb103b62cc85970b3619d434982410c76159c2b2856910721ab400788b3043a38c43328776811b014c0dd8c45008624b2033c6750b9e00b45d2860d1f62188c71a40598c1a3ec471a40558cea16642eb805316f219a433683c502c6288c046400980aa1c84004818b00b21c7c03086750916359c54780ed156a)) (q (ReplayFast.packedGroup 6 0x22546d2801d07ca394434240b9803a0a240dd8015010a00bc5d5918f07ca145c004825b11c212ec05c903f151e038c69d827f214e39c205cccdd1836361467487911df2155444586b718163a7c51b8a331c2e31944fc8fa30171155647f900119b9154e35b894a86bb05ac470892d06b9150e1ef83388a4f0f7c19f432b865620c212dc25b0521118644a848e84b70a4c00a82890376096c23088e301ea14f2230c1bb04b6225423043c9912a2fe212dc01d092200540048289010a130c0dd83c908aa146c071852707de012e02580f5027a3ddc6ea8dd31eae1f2c62d825a87930054004828903760f24293853f91c603d47bb8dcf1eae307c62d881b10321f3412d452799ba374429343c9803a124400a8289037600bc28b83e509a2463c19f833902ee0b140078f4302ca0f241e94527810a011c11f8f768a432adc7fe450d9202251c5108c5d18b61f1c3e68ef11b3a0ddc25accef1035117e1c881ba88b323dc47e8830884300241c8c8ff0fa22882195cf6111e6360a10ac8dd1a75062e3e8832a80fb25d4508851f13dd012e0ba85210429007603e82a300fa014c00e8015031611e4391804b011206ec44c87d31e92368c60f8c1d1cf629fc66c89db00421afc42184251c5901f600e8015031611e43918089037622641c88dcb22ae06c45778af31b6636648268e6b04060ca468e807d08422dc435f856317522e4c2918df1193a242a1c8c391037600540c5801d010f021c14e44238a161444687887a872b29fc5794391803a06ec00a818b08f21c8c0258089113229d41c889351a562a240a589d9130a0b6e22f8e90829731fc63e84ad1b3a3d2200ec04b037600bc00e8053120600540c584790e46022444c8fd9158e317462a8d951cd629fc66c89db16e2008c0a5401d803a0a4a0a5c4230d7a38b200ec04b037600bc00a818b0e4600740a58288831706ec25a818b00a61164286829b054600540a389030112226400487d3072a251462e8c5b1b2a2b3c6ce82db102114360c58290896f2a6455a89e10d21062e0dd84b5009600540c582930086455c66a8f57042a316c563418b837612d402580151132062c021915719aa3d5c8bc82148317005400484b50376012c54c818b0039116602588e2803b022444c87051a9e2dec6b28c5518b604d40978e6b1b3a16fc2de881b003a1b8c7458458896b012c0dd8899096a014c1f582a3037600bc54c8015001212dc69582e502ea34ec2729133142203ea272cd2b1532277468744b791fe157225ac04b037600bc00a8089113212dc049818515e63d5c7358c5b096a139471e84bf85ca34ec25f44e58cee13943818d47103e16f42fc857b1c3a19a2272c6770f562a644148cbd12e6015c2a4856f0ae216ec496857b0936188c00781690cd912fe695830d11a226b45088a86896f0a7425ac04b037600bc00a8089001229d46b78c5b1b3a29f40c7c6051a56063a259ca3b01f502ee7ab8c5b08cd021e049853c8097012c151804b010e06ec00a8089113202ec601448b8cee1fc449a8445218219a2222c6770fe224d456c8828810f0a4c025c01503762264004848b0966012c043801522ae336c22244b38376022444c84790966014c5ea87d3183e30742db8da31cf629fc2be857f0b7e276c0108ef7070e23d43be8bf8896711e40dd80891132343421a84ab1e9212b4258cc5d232d12b67788f3322d912ae6128c1f1de239ec0c181851cbe16fc096852687231f541c8898918ed012e00a848b0376002404488990096014c3e988191836309460f8c1919d23ccc6d28e7b0c1e16fc14d8dff037622643e985b70b0215fc2be87f506be3abc50284c91d350cae40c8c1f1b4a38f2025c015091606ec0048089113229d421a83e100962a3c49a8d2b054a13a414ac54708d60cac55a404b83762264044843514fa1f546128c1f052a16dc6e98ef11cf6012c09681850a4e16fa245c1bb1132118221ac4350efa36fa230c01500123434144444582722dec01e8488804f038400a808518062f9c01380ae8873124455084ad03c1105621c885313050ea647888ff03ae19ba1d3c2a305260e160dd863d0f5a1e9c1c28093002a18d431983a7139a32c47ab8d2b1526316c4a388f11d221bec37889a10a7a173a1d3c0150c6a189c319863d03760e9c7ab8c5b1296251c47883a50cd2225455188990dde1bec2488dc4874f3ddc1d888ba870b32f465887ee84832fec2b489b9033102de126824f1e3e38a2024c8b111e219d402983a700b217e432d85fd0c4633342e9868d21aa24645308479112e01ac8038601128615741c287c70f9a317462a8ef11e6629fc0c1820304020e4c05b80490349016633a80530c7609042b2856910e22de402c43a7916223c433a80530ef218d41d2894718ba316c7788d9d10361c0c0048d2f1a0a173c34a806b107209e42cb818511ba2eac25f43a58cea18f43948a8a8577169c39f82ba874723cc47c8eae873f2b5433a86ab1982014c0dd86a70cda19a43fe8fb1008205a424d802d001d0b464cf89a10b5507564458dbe81df2a6481040478f22011c6ea40e3951e408205fcd151035011e05f8047002902fe3c88d9922e5011e3c881fb008e09941598ceb1025011e0fd8047040611143c880bf01de038c67f8519000e09f45898cdd1602306c0ea8ce91b0a1a8c1258d9f0171) (ReplayFast.packedGroup 6 0x3940998c550a4639ac53f8ba91a3a16f47a88eff13122742013c4c30cee00741f281bb01360054042804b09220e9c14e8aa10a5a024c0c28af11eae3f3462d837f0706251c1a182a711e2017c1a083d9004e05dc5fe863b0bf2197c88940878376012c04d8151002a0074043815114460f9400a808509220a74550809309a240840c28c03207a2bc47ab888b10fe10447e68c5b0706169c1538b7506720d0459982f7057e00440574151802a02140048a7d0faa10d46128c1f1ba628844458ef11b4a04b409988f321de15c204dc8e302a2014c0dd809b12060a6c00a82e103d20a34547830504f10a360a880530376026c481804b003a0a6c08b801503d20a34170c46105450a36481829b028e0fbc24882a301c61f4c6fa84f91ace30941618acf1ad60d0c19c82d9076907a60a880530376026c025801d03d20a8c00a81bb112a0544029809b0536240c24741e98fc6141c00a829b1206051c1518df5184a307c60c8e8d159e39bc6c78271219e24141f68f7d14ca299c0e1857f13ea266c1468c72813700748c78151022e0fbc04d81e919e60624470903e831326e40c4861483d3236417084d881370da40a88053009606ec04d889503d10da60a882a283d323fc00a90010ae9026e00e918f02a20fbc2488849013640f40e983d30aaa0da20a8c8e30376012c00a808503d23d6c7ab8c5b008200740a8847509222a3c1c384e91ce214b4152897f060a06d440f8d471d2235fc50c839a870f00740dd804b002a02140f48f5b1eae316c0a884750922240c5778db3027201041f780e309f2359c1d982c305b20ce20a8c1bb009607a4020804f15260a743f8838702a239c4296897f1a5a3a421c3c04b012606ec176c53d002905460dd804b03d2010400e83ef01c6359c1618279125e007424881bb009607a4020867707de005413c834121562a340bb816d02a108de00e84910cee06ec0258041002a2f9c546840d02ee0544855816c809f06ec0258015010a3d6c7ab8c5b1b9e307c09c800919ba013c12d41e991c60054042804b003a0fbc0dd85af03d204ec2558551012605f45788af319d236647358a7f1e3e0e1c738843f0a8626bc17688950e463c2c68e90d10a7e381476e80b7046e091c0d58bad033a31c47a88cc685db007423e8511231e0fbc00a804b11c225fc6a182ed1bf5150e049813b010a05f45788ce91e3e3d5c62d8aef1b1e393447f87e31efa0a842a1857f0b0202dc3cb81ab1882297c4fa8712870f012c04981bb02760054042817d15e233a478f8af314fe39ac6cc801d0b7634ac54980e303c222543918d1d08d6434472b838713b516ee09d8015010a024c0be8aef1b1e393470788ff1efa15fc2a187e302760054550902109f240f47b1826f14ce10441098e088aa30a74255c5ab03d300748c783ef095607a449a838d1a61150e44a8093010a284a255c5bb003a463c2f481e9809612ac049801d231e005404283ef03d205f4095809f03a640da0f4c1e90376150c44a900283d306ec2a1804b095616bc00e918f07de005447888d919e6171c4798723112a024c042817d15e22bbc5798ce91c1e366453f8f1f1c0a1d8c2a884ff042609a40f482468b77012c25580930b5e00748c78015010a0fbc0048cdd0f22306c6128ce91de23ccc126817d042204ac32b85ba8b5f00748c78015010a012c1f781bb098616bc04984cf099216dc2f1813b02fa2bbc7ab8e0f1c9a363c62d85f5112a17fc54981e119e6394446c45ff91fe400a2fac13b002a124422a8aa111fe1f8c7be90210afe13e47b18e0914cd178e00e804b0b5e16dc261918f0bc617a6549893503c2236467945e3802a06ec02585af0a86024c65681bb003a012c1f780150b5e150c26484cf231e23c446c8cf30aa2171e09585bb813e0ce22a8c723112a024c042817d0aa22bcc2828a5914fe3a6c4e8895d074515464798723112a024c042817d15de2bcc7078e6b14fe114468e876308e23a6c1d1895d0aa231e22dbc2a5002916be255829d0b57012c6ed8014895712ac14e45a382560bea2cec01508e211dc2caceef202d12ae0dd8543112a00748c78015010a012c1f784ab1a56340c17d44ab802a00240dd8895010a012c2558a7c8a8700748c7804b092223842a1808d1455129625290a2813726e404d80b88afb002451045758fa6002440c45739ad2060211bcf2b1d36068411b45719a121adc685456f801212e22b1c87f1116302c6158a21128e1f243e78c5b1e5636743c4881a8abb37447bb455586b232a2025c04b0521154e8c7827e8a7f01d461c427f9ae20f4a025c04b0525096e4a58c090d6d04d61d18e9a8173463c293404b851206ec00a8009010a02e40258895026a03d47bb902915e6373c7ab877f0f1639ac60f8c5b0b7a3d243718d74826b06ec144804b002a002444a8d0d11c5012e0dd80b9002a0214004828904b609fc09a804b11c504d6042879119ba011c6ea8c1b183e067409a812f1b0a369467f886d0aa509fe0dd80b9002a0214004828904fe222c43f853f0f22011c1958dd5033a04d425dc12f1d1509fe05c81bb120200540428289168a45ec80240b9802a0214004828904b600740dd802f0f2233745d58c1b183e463c6748d851b4a39ec66880b9112a347413f8f0b128206ec47a8a3712ba3bca13fc1bb002a00240178cdd183e))))) (q (q (q (ReplayFast.packedGroup 6 0x30647788f331b4a363c0c281830c1e04b409981050036080c0fd846b08e607141328263017234ac547854681731fd46af832b1ca627e45328d77074631ba014c3e1004e00540048491231e00a4310806b14e902be66588c281370cb41ea4047803a19d421b82788053007433a802711c2023413c80b90b32126c48c402785260a4400a8009037600bc01488f1004e011c4a38a2118ba316c3e58ef11b3a247416f80871bbe206a023c015001206ec01780270512026c66e8c25183e3bc46d2804681370f8428b801d231e1884623891880530a4401481bb005e0054004802707220a242688cdd1ba201ee004891d05be021c6f48cff1d1601ec644809b0efa3dcc3e58a2108c6206447a818d1836282c4208fcd094d026e6df881b1836307c6c28da5146e251c41e818c810f01e4078818480f702fc67f8e8b1ee61f2c51084631032063460d883d0df9012e3fa835f05c500a60dd8027002a00bc28b800907c20a44144802919ba309460f8ef11b4a011c248918f01c635c4698404781060d7c3dd87f505be06146218d088053009c00a800908bd009e00e867502d6009c3f98029125a159c1d28bf28053007439e86750eaa19bc33885fb122e17f42cb85990b36169431e86ad1072003c4bb8028804f007433a8053037600540178027008e012c4b585f9122e17f4660806b12322eac1784047837600bc00a800911e2011a025c1bb005e0054004801d0cea012c4a38a2118b6280c6ce85f9122e17f466e8cc105e22462025c1bb005e009c029804b02a9011e63d8288804f00540138009037600bc02982890f22011c66e81a1033e306c6128c1f1b0a3bc46d28185047e1ec2025c01d0cea06ec035891707521fe47d88cc121ed009e029808306b900760dd804b002a021c03d801d004e0a8c44a808522fa3d6a013c015003a06ec44a80ae803b026c013807b0f5600742d9817519aa2714462891f0d5a25fc6878820813701ec043804b14460a8a03dc1bb010e005402580090136225403d81bb0136225400a80af8096021c0298085220d026e013809b061a3354544801d092208642d583f908d1026e02581bb010e24043ea834c810f021c151808700a600740138015009606ec004809b112a15d460f8c1d1b4a29fc0578e5101ff34ac44a83e5013227fc07f80d719510266235809919e503fe1f2841a815f06ec0258015010e014c04d8575183e369444a8e3c8137009c00e84910136139422a409b804e2a6400e8491010e014c02587d3002a00240dd88ff1d7230646c7809b09f240f453389752029026e013801d09220f9404d80ef1a1e139c6f288dd0055021e00e80270136005402581bb010a021c54e829d01263ddc5788aef15e63d5c7e68e0f1b3239ac62d80af027603fc44a87231c0a05fc2de8945002a1c8c1f288f10c8e375c0a289ff03c232546984145802a11ac6798e57092e165461b40ff809602bc09d801d010e009c54e829d002a06ec0498f7715de363c7268e0f0f560f9424884bf11fe1f8c555857f01fe308407740ff802a13e4288903d04e209bc687841112ea084c77e8e0913e629a2057c0870376005414e804b012614f4043801d004e2a7404d804b0f560f94248808b103e232c46e808d10721cd45598163077d021e00a80850096002453a801500960a940dd80150012026c0428027009600742768087112a005c544893503c211ac679814b013334dc4ec4017802e29f2043c0270f6e13b400a801d07ca2a640c780ef207a25d42908422804f012c0dd802700a6021c14d890306a60a8a043c0270546005404387230376225401380530136012c2ba8c1b183e33a46c28da51cf6250429f829b09a21e4475a91111dce33fc0c64087804e0a8c00e8491004e014c04d8015009606ec00485750fa6306c6128c1f19d236147998e6f1b4a021c6958a8f08aa0a6c26187911d6a444451b8a3312b602644a0888b10fe36d469f87450d5e02bc0a28cff18ce1adc7d1896d13f6388479681fc815f193c150829e813327cc4ad88f11d8643d44028ab71b69021e0dd804b004e014c00a8575183e36947378c1b1b0a33a43e9809b11fe250414d84d10f223a3c75a91111df21adc5cb8cff0b0203fa027c3db106a20cc49b40278136005402581bb010a021c09c8f5b15e22bbc7ab8ce91f9a393462d8099004e39dc481888b10fe0a84027809309a23a1c864404f809e0a7204cc89505f5009e013804f0cee2a4c0dd804b002a02140438f5b15e23f3404d829d01261344447837f211e0e0c0578535010a3d6c5788ce901263c7c3f88f5718b62bcc6cc8d850272300c4a3888b18160e8454a8c65013227cc1588a2f14661ae44b640af8136012c00a80851eb62bc47e6829d01260e0c15387f1152602ba04cc7f1010a1c0c3868719105202643bc8afc815f012c14e8093003a12440dd8015010a3d6c7ab8c5b1806251c478833907fa08da027c04f010f009c0dd809b002a0214025801d07ca34ac043829d012613440c28af11f9a0dfc1c18343054e14f40578015010a06147ab8c5b1806251c5f388f102ee09541ec40af9a562a4c00e83e5126a1fc42458c4d05a23a42043cd2b07ca00540428009175629d421a8935112a158c07188a109b6356c6f282ee804f06ec04d8015010a012c511860902a2021c01388950e4614f417d894b01e2) (q (ReplayFast.packedGroup 6 0x455a08fc11f09d2006c09c80150012011c00e849102ee0fbc0718cc11ace1e8c1618cdf214a374a0adc1bb002a002400d828919ba307c6d2815b011e251a0adc0470a362a3c24883ef102a09e20a8c7eb1599019e5428cc113be0a12025c01d0b3224bc39c4047808e0a8c02380150012117c0294047803606ec51180150526054402383bb0511011e00a801b0096288c149800908be0074023811d0b36019c5d28aaf19823ec42fc8316808f006c51181bb05260054004845f05120544041801d11c601240238791025637520a8c01b009606ec5118293002a002422f801d092205442868a9902b61ef407a8fb103d206040c2812b00d6245c2d48e34846f16647e541e980360ba40dd41518036288c0dd8293002a002422f890102a231ec471417f99fe140a0adc17f003a06ec33c815b1196237402489c7107105fe00e8097155d054600e81bb023e056c13c8049138d016e88d811c809706ec00e86870cea009e210801480370074013801b0d0e1cf400a8aa102a2012c69584bf088a016c31e879d05ce2b644d08439118a34ec45c8dc5097a159c66685411d32167c3e082552135016e00d801d00962a8439e8d2b088a054414e80150d0e2fcc3f787eb159a1ab402d817f03d2318c84c8ada83d30544013801b003a012c550873d1a56111409d829d012606045778e4d0d0e2fcc3f58acd0f8618ec2ed864b0af633320bfcd2b09220f946578fe91a762aca02dc01b1542012c00e868717e61fac5668151004e1cf469584450276005414e83e102ee02945778e4d02fe0474025801b003a1a1c5f987ef0fd61ab4550873d15b6016c703417f8c76176c45a8ccb118623842f94177892206d2025c04b02a10556112818f186d054600d82a2809706ec00d801d053a1a1c0138cb1009618f43ce859702a20e7a025c17702fe00540aa801b053a318c84c804a8333363c7078c6f1d36084c4fc826d038a35da0c7c5051d35055600e801b0d0e2fcc550829d0e7a009c0aa8baf0aca18ec32c8ad482ff006c550801d0e7a1a1c24883e5074e371460083b717e505de00e801b053a009c2bb8155996206ea0a8c92d0ace3332025c01b0095040e28c82b91711012e00e86870c723a6200dc01b07d6012c54c81031a561394172830d0a8e44cc69d89e11325040e00d81bb004e005402985751832363c60f8da51cde30947468f3305361f4c004801d11fe040c3fa87bb0b4e20c46848b77172a31ac0a8807300fe3a2c0a082111efa09ac0e2859282a31f4c6ff860f1ca613fc1098e6104da1ba44cd410380360fac013801d02a1012e0dd8027002a006c0298575183e36946128f3318363614674829b0fa600243c8810309a2444475a8a3712b6055454781770fea012c8c382d51d1631940e080731f4607ea0bbc01b07d600743458053092202a41b0833f1a7e316417c85ad037e174c2b489b882ab06ec00d827700a5054624880a906c2316407241458a8e464473884e3198225fc8548e748207007400d8029022e0a6c3c881bb004e00540298575183e36946128e8d1e663bc460d8d8519d21f4c1f5868b00121eec1af87f505c63abc0a281511bfe183c74d84c904261194125819d1466040c2518141186d05465d18c251d1a306c67483eb002a01ac039807f03323a2c095821104de09ac225850903ce132412541459d5e045c60f8e6f184a3ccc6ce801d01ca01ac5fd8dff0c1e02d474d8a2715e9039600e868b00a606ec0cc812b029e3df41208d8c8053124416b401b804e00541528027002a0024014808314ea006c0c780e514f9006e0138015001206ec00d8029010629d40728a7d1a36206440d8d2b151e24d43e187cf0f123b0c1928f2b13e6319c6028af115e63d5c7e68d851b32316c30787f5128e252c28188a7028a0dec51782a912d9051626684c71ff1039600e8027002a00240dd801b0052020c53a8675184a307c7788da5010e060c4a3894b025635a4478850317da22846958a8f15021aa439b8565174a0b3c2ec402980520f9424881bb004e00540048a7500d618846f28d5b07221152014c01d07ca12441b08679003606ec013867501ca00a454c818f09da022c077890d19821cb481e850b0bf2232c024897501da19a4526836e81cb124400a800914fa20646958a8f126a11543e18742805306ec00e83e509220d8400a8027183e36944a388f1005234ac5478455023602e66ad81dd12fe37ea014c01b0376307c6d289471296216400a8027184a3bc40438c1b1b0a3f3400485a7005205440a287d5002a3094778808718363f341f280091ba6060405c806b00da03942018be50a320a9c5a8835506f505463ea8c251de2021c7468f3318363f3426684c7017204b41dc8d691d362d546848f0103860d5442081fd04da388c1be40b98faa309477880871832363c7468dd3030201b40728cff1e024452014c859184a3bc40438c1b1b0a3f3405c8029028b04b46b48b551a1220f44208a2f06f603c64fc835480531f547468dd3005207b420c827114a628ba05cc7d5184a3bc40438c191b1e3a3426684c7005204b41dc8d69162a3a6c78081c3088e09b46cd8a6280531f5477880871d1a374c0c0806d03da039467f91588037009c00a8009003a00a40418a75003629f440c8935173d006e00a8029010606ec27488e307c2009c0048c25183e) (ReplayFast.packedGroup 6 0x3bb477887c3030204ac71a4151803a166c0a8816882eb007433a8bd682e30174070801b0376015444b912f00a505a6029801d0cea006c334866d0f861fdc3fe812b1d961ab479f8bca82a300742cd80e100a619d408f866d1f0e18942e9801b003a01ac766837080bb0174024917080bb006c0dd8055112e014c00e815102d217e4076805d0e5e020c0b888030b46187a0b8c0550036007402e80530e0606ec44b8b9f08c501760b480ed0bfa17e42fd8151003606ec02a889700a6007433a805d0ba201ac1b8800905f6118c09581b880bb007433a85650ad2159c356800f10721ff44d5867100ba1c020b4c151003606ec02a8897003a19d47fb87c30fee1ff42c285ee82a3006c0dd8055112e014c00e867502a217e42fe80ed0c4605a42e887030e5e118c04185a31f0d05a60dd801b1296316c6ce801d00d60dc417d8f4902563e1a0b3c01d0cea15942b48fb10c1a19c20a8c01b0376015444b8053003a19d47fb87c30bde15942b48fb1008243ac076c01d0b89015600e867501da0154070811d012e166c0a8815b17a631120adc01d0b36025c029867500361ce433687c310061fdc3fe816910121ab46e7913f17950156076917100a903b600e867500a603b408e80970b36047c0a8866d1c6a056c6968fb082b700743634151803a19d47f3411f82d2288c0b340ed80920152034c6f3001e20e417f8068809306ec00e804880ab006c00e82790b321ce402a8d7b0dda03b43a3801481db007433a85650d8e409431d4055803a09e42cc8675006a381c02a8fb08177007433a801b0e721b1c3fe8746814b1fdc3fe869319661ab2046c01d03dd00d600e86750069011e3ff8738806b17ec2fe89191a69006e00e81bb0036011c00a80350d0e0a4c14e82a30272024c05d803d014a2bc45778f571f9a36cc62d808d01da047c2d987ab1b5e2fca08fc4fb09a239dc831908f211622047018faf1e7903b64718035008e007434382a3011a06ec00d8015053a0a4c09c80bb014a2bbc7268af119d2020c01e80930e7a2a3c07688a1023e15ec3a4864d1c161d5c45685ed0f861f7c70f88291a9a09843bc8248823f007401a873d0d0e011c54785cf174a159c41c899f085d03b60dd8035008e0074151829d0036005414980bb007a023409c80a515de36cc5788ce91b9e024c074888d1102140c3888eaf16ae31bc07687df0356265c23281a909de133c72940ed827202945798d9915de36cc70780830126382c76790cf04120ebc16e8e031cda1b746ff40e98272400c052408d806a0a4c00e873d0d0e011c54787f1105205c431e808d0b2e420a05dc047003a00d4343873d151e12446e28a8d133e2fcc0a88ad0806b00d4029801b003a011c076830d0522051c3e9801501760b940dd89030d160024074846b156a27944f084971326047c8808813119620e46978857040a01ac5fd817f016a2dcc5f0411f984a307c7998e6f0ca215ec21985d681d3056c08f803500a6006c00e804701da0a440a387d3002a02ec17281bb1206002446588390326215c660874d03d2204c102817502fe2f745f08fcd1e663a3456780e91bfe183c86781a282ff02ec00a8009006a014c14887d3037607a4409878b02b6006c0a389030ca2193c10c8b6916da366459790cf02fd086601a805300360a440a387d30376240c32786510176005400481e910261e2c0ad811f09f605fc5838b051f9a383c074850304320c940018005038a16e2074c34918520ebc28082dd062203a210cc1bb210a140a0bfcdff0c1e3fe472983250e2207142f684a482eb056c0dd801b023e00d40298291028e240c00a807300fe0c540ba8be1159e0ebc1a4834702fd081605d878b02b606ec00d811f006a014c00e8291028e1f4c00a8903128a31741028e8d038a24141358501047608f46254175806a014c00d8291028e1f4c0dd89030c9e194400a815b00fe01cc05d878b001222340ba831d044a2da45b68f2b1b322cbc0e28f6483d3056c0dd801b023e00d40298291028e1f4c00a80bb120600246128c1f1e663a345678e6f1b4a433c328864f1cee05d46eb8dff1ff2394c5cb87111a5217b41d78313169905d60ad81bb111a006c08f803500a60a440a38903002a01fc18a83af06920d1c2c5415b808e03b466a830d006a0fe452380e2823f238c076c03500a6006c0dd8903017600540048c7a81770a6c01ac015017600d415280ec81f701e40368d5681db011c66a830d0b662a3c00e83c1096e019c11540358036011c05d8219027a06ec4818cd5002a002454784ed11c60a243e9803507fe020c8ab854715de2bcc6e7846b1c9a366460f864f0406080440987510d7607143cd4035808e13b43db828911c633540ba830d05ca0864547801d092229ec07d8a41119629cc41c8dc510e633043b8876d006a0cf448c85cd0b962e1a01ad041006a00c412940bb8376006c00a80090176047c144813902a623c448180ed0912020c44682fa82a7251c5108c5d18b61f243e78ef11b3a054c25a40ed803a19d40dd801b002a002405d811f008e056c66085f90fee19a42cd867901d9056e00e86750922006c05d81bb002a002408f82890272011c5478a1f223601ac48c86791ba617f43e180ed0cd1047e66e8c7b09a2306c47e8ce91f9a361482540bb802a056c152815b0376005400d811f0176))) (q (q (ReplayFast.packedGroup 6 0x19600e80130d0e26ec2fc80590c761704334404f8026014c51187f0808f004c00e87e90fe226ec01a803e80770a3c009c1bb0076006c44b8013008e1f4c00a800908c5011e00981bb0076006c44b8053002a11e40238083001212b42314047803606ec258803a802706ec009803b0036225c00a800908f20a24686804700a6062c01789030c0225243e587c518ba315462d8d9514fe36744ed89d9077a0c942008c7110560ab4879899c808f06ec009803b002a002400d88970512343407a9007011e00ba01dc03b0376011c02987d3009e240c2be8014809f011c00e80a907ce013c032811318b226e417b82af1a85019600e80470d160f9c01d801501520a6c0df814f048204ac02987d3009e15d460f8da51cde30947468c1b1b0a002403280690bb636343254069803a18ec6a087a080cb004c0dd801b04b21f4c63d84d10f220d7c47d82d5017e0a5c64484050f72112a027c03b008e014c00a8575183e39bc00980650226316400e80a907ce26e417b805303760d844918531009d01961f3803b003a02a407240478076011c3e9815f0029011e034803b0376006c00a8009008e024c4048dcf1eae307c62d870700ca206a023c01d0cea00ec5118047021e17f401a8919012e02942e94097803a17f448c80350ace170462280ba808f002401d8a23002600740dd815311e2041401d8a230026025c00e8675144606ec02387390cde165c2cd869302da18ec06a85650ace1ab447388b30eed043e08780e10cf23b440ad410f808e23740258fca80d300ec00a80690fa6057a034c1bb0076004c00d80150012005c1528935003a01a4082c5fd006a246405d85c1014b04c42cd867880d324d400e8069008e025e070815b0cf101ee2d382590e7e3422034c69b0e72165c3494047803a19d4052403f803a19d4024863b0aca15a42b386890cda38c4565403b85220054009828901ea01a40238015051201a401f803b0012200c025862b002603d40dd801b00f604ac0c0846f06a101ee00e86750376045c7ee403f802603d40dd801b00f6309460f8ef11b4a021c0c08185057600fc25d407b8012006c7a483bd1d5a1f340b24069851206ec00a807b0076007433a862b12d6004c14480f503760054004801b00d21f0c7a48c1b184a307c7e68ef11b4a021c5768181057609640608b3b00c501a60b5801d0cea06ec33783a9021e24b201dc013051203d400a80690076011e0af8fa10f961f146e78165183e0ef201dc06900260a2407a80150036007433a8167008e200c04b8779020a40a4622806b0ace00ec2ec404782ce01a40dd8013002a0024480850d008d059e00e8166808f0054004801d009201540b98597008d01a614481bb002a01a403dc02f0026006c0dd914d09a211bc03d406980260a2407a801b003a01a43e18fb1199e159401d801d0cea1762034c01d00d2059e2fe8035123200ea034c16b003a19d40b3896a8077007433a8015003601a401d8d41223105a600e867502cf012433741658376004c00d8f2b1aea3d641bb415f8376004c004801b1e92118c5108c2510fa222447a8ef11a12021c48e82df19fd054645a863a829b2a0c51c8e908263007433a8d410d2600ea034c01d0cea005400d85650ad2159c2e08fb10e8e18346c98b4100d100ee00e86750c7617ec2fe801d0cea006c6a085d30e8e16642cd86cb1072003c427803a822f23c4622810f98f62372082c01301ea007433a81bb00361ce44838597030211bc3d040979006007433a80590c76056c289868280ab007433a863b0ace08dc0b340138376006c00980e1022e015444b8095a25e005202ac013022e038402a80150ade06ec009811701c20154114811d003a025c17b83df02ca3dd41ef851d1c21004e02a81bb00360254478801500120414009801500aa04c43e9810e826302540dd8013002a23c40a6829080270054004809511e201540dd801b0026041644b8025002a006c23c81bb112e002404a88f100aa0a44041860112922fdc3e587c518ba315409881371e6629fc100820313b2114c0d24013802a002404a88f100aa04144708d3b0fa23ae46128c1f1de239bc0a8900d002a002402a856f05be29d44e6801315cd054604a88e11a76463c00d81bb005e2a940a88cf303a613640b2822082a3145c8c783e1003a151c2a9815f1232149a082c01d0d1602a41f883d113720b14133409580aa04143e981bb00360054004815101290176307805c812b06ec02a8105002a025400487d31562007434580a907e20fd48c788d919e606220a8c89708c50416148809580aa006c00e8095173e04ec0828f3f0029041600e8095173e00540dd801b00aa15d460f8e6f184a3bc41f7813b0ade202c4e682df0026041405e864f1206463c46c8cf318d104f61af887d111220c204ac0550376006c04a889702a2240c09e8bf7010600520a8c1bb012a006c44b8055002a00240c58529039e020c00d84790376225c7788d9503060c9c09582d907c20f6a04ac0550376005404a8903029b451402a810f037604f4481801d05be3e840a68d8300aa1f2c00d90fb0511043e0dd89030af9025600a800900aa06ec1c883df003a14a413c82f907aa035c1c5903a80bb3c944ce40558376006c00e80530cea015444b805d01c20474087859b02e202540ba815111e2175c4a4870318ba) (ReplayFast.packedGroup 6 0x1a1c268804910fa222402780d10cde03340908031012e281a068c04f003606ec024888910fa01a401a8013003a26ec3f4879d00ca011c08284d100d6014c00a806d00f20f943a6892d19ea213c04bc46b19e60cec24b82d901a227d404b8b5916be363c64b8e33145e25840a9409780d200d4009801d13761fa43ce8065008e04142688053002a01e4070874d0e06006c1bf83830696025c4b0819f145e326c5928f33049e07f43cb8f2c81a301a401a8013003a26ec3f4879d00ca011c08284d101c2005400d88311d5e2cec745821101a2107c74d850513161d4a068c01b002600744dd87e90f3a0194070874d0e0601a400a8961033e091c58f8b2314fe326471980a4809f006c0dd8049111221f40348035002600744dd87e90f3a0194023810509a217e4029801500da01e4070868711e223cc337883102560ec459d8e8b07962bc415f821119d2067c123404980d200d4009801d13761fa43ce8065008e0414268806b003606ec1f280e10e9a1c0c00a80491286314c62a8fcd14fe0e0c153834108d633cc5ef89d9009e276a02ac3e5002a24b467a883b08d633cc0528bdf13b2013e24b9026809301a401a8013003a26ec3f4879d00ca011c08284d10bf201ac029801500da01e400d81bb07ca03843a687030d0e23c4479866f025603340908031068211ac72d810f18e9011e0098292806b00740098687006a011c31e87ed0b2e22ec39c804f0092420c622404f803a004c34386370379011e00e80130d0e045c65e80df006a00740098117197a1fcc02783e50d5e006c0dd87f1008e1f0c029806900aa03d4268805902ca01ac48c8ecb016a03440ad81490af6198c1eb83d905b213e4081888902263b640988ca119d20582089c01b03762224029801511e60e8c0c28ed71e56373c38781c5168d040e034805301ea06ec26880590206250c62981131f91040e0dd88f3020505260098cbd003a1a1c703411398a633a46d2806909a2053c15c81488207014c099806901ea006c0dd84d100b20074009868711e223e433683d90af613e40898b1b16422c8c7078d8f16be32641bf81030705056e0348053002a03d400987f3003606ec3f884d100b232f4357804f0f860074343817b15e22bbc7ab8fcd1c1e363c62d815b10fa2224703866307b213e481e827104de1d9420881c5042623cc83a415b80a601a407a84d1037605ec5788fcd07063d5c62d8af314fe006c02c894304e623c415b83d909f2056a0b2c013022e007434390f71979040e0818b5106aa084c4fc826d2172335c531411380a604b4034801501ea006c0dd84d100b2044c0ce82470426095c0b38b0716163f346d28d0b02c9059e0fc81fb137e1c3c192416586fe0e0c15c81788227014c096813300d2005407a801b09a201640a48aff1e5a2d7c387898906fe2cd4089834e82b701a4268801b0376014c07a801502f62bc45778f571f9a383c6c78c5b070630dc138826f12860ae40e2821311f241d2087cfcd06fe044c087411780a601a402a80f5037600d400e80130d0e006c41482930a6e15145498a9d1446134401f8059022e01ac48c8ecb016a03443378d5907a623c4496857b05b220ec0a7894310fa04c40af816116362c845918d8f16be32641bf83831c660ad40ad8ed702f227e43354161802a01a40ce84d100a603d400d8eb5048e1e5c12e825f04ae3b646538f3303f2273c0fd415f802a01a40ce801b037621f402980f509a20164511817b17de2bc4577879719d23f346c28d8f048e0dfc1c18213056a05e40adc9f5145e054e4de866a8263006c0dd8053029e250c43e806909a203d40988d69167234244fa815316422c8c5af8c99070628bc4b082be82a7014c6b48b3900d203d426880590036054c15f838316be325c719814882a701a400a801b12c2067c5178247049e323c12e825f0f2e3c12098c06900a6005407a84d100b2006c0bd8af115e6373c6c28e331e5a2b0c6f481311e55053e0348053002a03d426880590036314c62e8c511b4a33a46c28ef11b1e38cc0bd8149033a091c12e825f1db10526029813300d2005400d8aff1e5a04c638787e113122d1a08bc05300260074343829310522a4c01a8a23029200fa087c1bb11f201a4029801501ea134402c801b06fe0e0c08b8247163e2c8c53f8c991c660adc098810e822f014c03480f509a206ec1c1837f11f2005400d81f3033e045c098c95d012d043e029801500da288c034801b021e044c08b8247163e2c8c53f8c9913a6293c517411783ea079c4ed8c7518fe36147468a2f14a209aa089c21304222852087c053002a01b4034801b08e207cc0f689b3048e2c6c707805b84d6297413440599e3e345c747405580b601540238058820b17e40098053003a1a1c08e859b1a5a19a2072c05300d2007400986870cde3b2c0668d6d0241037e46588dd1072166470340d59c3a16a439c405b803a004c343805a808f004c3f6804f0c7a011a02cc035003a004c34380590c7602342e187388177004c00e89bb0bf21a1c3378e35188a17042e4884f01bd025e03c806d057e025c59940a593aa28bc4fa8ed6812f148c1a58b7480ab004c00e8687006a015431e8097205d015600987f3014a012c01a801d0d0e016431d805510b609e2052c03500261fcc00e868702d2025e0b0860d123235b2034c0130539)) (q (ReplayFast.packedGroup 6 0x2bbc707801300961eac6958a93003a1a1c47888fb05aa23445d089bb10521f0c61b844905e614240e0821304d5013e025803b042a00ec02383e50092012c695803100d2004c468804f18c6014c02acfbf2025014e00e80130d0e00ec549804b0f5626ec4148acd05f22b42027c01300762a4c00e804b0f5634ac4688acd00621a1c0a880af0c75012e01d80471a5600540348093006204ec00d81bb009213444e68af115de3d5c6748fcd1b0a383c62d8f1f06fe38cc4a3835f232e09641a188f111f60f9416a805f07b220c4795816f16ae07143ef80b504d6084c1aa40498376006c01d8047002a01a40498049200e46648cd4049808e06ec00d801500d2024c478919b112e44ba01dc01300760a8a01fc07300fe33fa01dc031007606ec6588068807706ec0178013054601a401f84d1006206ec47f801b01ea251c6588c5318ba314401d8fcd1b0a3bc46c782df200e0dfc7478e33123a021c0c083010a2e0f941a18de902562d547958cc50fba262445080f114bd00fe01f8013054500fe01881bb11fe006c034801d00261a1c023813b01261f8c00a83e1200e463c0258c5318ba314462a8ce91b0a3bc47468e4d1b1e29fc0e8817d1556076403580790af6012478f803f009e21f4444833f0bae38cc6798703092e02944b08154809f01a478f80310fc606ec47f801b003a2f7c05b8797155a297c51489d2809300c43f18069099e13240248f2f04fa09ac67f81c50bd6013a025c01500621f8c0348093027606ec47f801b0472012c43e805302fa2bc45778af319d236147078e4d1b1e366455581d900aa38cc76c84ff0a0a4204034801b13ea3c4c757870f1c0a3a6a02ac03100d2006c26784c900aa000400281c10b12012483484a5053209f202ac0690992133c01887e3037623fc00d801d02aa000c0ce863f05d627d424c8a65172a3c02029c1bb003600c447f806901260054803806b00f201b419f833b08d633cc153849700a62584267819f15ae109c02c8ad317ba326c58f81d9145e091c454821101f5014e00d81bb009621f401888ff047200543f18069012604ec0248ff91d363cbc112900d17ba2f84674910d1d1a09ac0e2804f835623ba025c1bb1c7a00c2024c0310fc606ec47f801b00d214144c58c3720e2299a01fc069003611dc23881f303da3cbc83f8246806f261c105403591b233cc1ef833f0672028c16181cc806306ec018806900a6005401a803d0036225c00980e9052500d60098037006a1fc449a8048806b00dc70e8035002600dc3d58a9d006200540298069003a01243f4803f18c64264670403f806e004c3d5801d009232f42b2803f0cb21a32024c0130f562a7400e8687105226ec2fc85a90cd100de00a801b006211e40dd889700a601a400e80130d0e012454987f1126a34ac1498e910126261402580370c5619bc072812b0e0641841ca89d88097004c00e8a9305261fc40298687070a01944144049802a014c0188083003611e403481bb112e3db401a80f509a22b2475b82ad008e012402c8f2b07720e8c8019060806b00d400e80130fd226ec2af4035a08a00d2024cf251c322f7a01ac03500a6004c01b838500ca004c00e855e806f00dc00e80130d0e04747658f40806f007400986870b8a023427e8668806b41140b580130fe6007434380ed0ce100c60298069003a004c34381bb006a26ec3f4879d0bf20194023810518c600c402090a10cde311446e80470376014c034801500620104009801d006a26ec3f4879d00ca041463190a1017614d454986870bf219bc622884f0092150419e80371afe27cc478813901c21c0c00d84d1009605ec5788af31eae3f346c28d9918b6390c4478a2f1286272c5a6404b80d200d4009801d13761fa43ce8065008e041426881bb0036014c00a80310082318c85080bb0a6a2a4c34385f90cde311442780490a820cf401b8d7f13e6012c184843f05b220ec478813901c201e4036804f16ce314c1d7894306920d1c43e8e72809f3f346c2837f145e25845214031809200d4009801d13761fa43ce8065008e0414394806900360f9402780311526012c49a8d2b1d2226dc22e8b10809f00d4009801d13761fa406a4049806a004c00e89bb0fd21e7403289190b923b2c6ac403180d200d4009801d13761fa43ce8065008e04142688049003606ec1f2805301c217e43a68703002a1a1c31c804f10fa22242e9857b006219bc478892d19ea213c2358cf30676125c16c809700aa03340988b4d02be3da40b040cd825a0d2c83c817a80ab3abc02a409780d2005400d81a11c66080c7998c9a80ab3b5c79581c50fc23c947998b348063006c0dd888900d200d4009801d13761fa43ce8065008e0414268805301c21d343818015025603340bd812115e22bcc008803119d23f346c28d99140e0e0c7198e0508d60afc1c78f25167206ac888404f803a004c01a89bb0f3a01a43f48065008e04142688049003606ec1f2874d0e06005402788f119ea250c2358c5318aa3db46c28a7f00a9013e0dd8053006a004c00e89bb0fd21e740328047020a03842fc874d0e0601a4343801b0cde04ac066817b02422bcc7ab803114fe316c1a0827308d6396a024c035002600744dd87e901aa00740098035137617e43ce806b00a600540368079003606ec1f287e900ca011c082874d00d2) (ReplayFast.packedGroup 6 0x4dc32284570a3226245898f971cc104be00a8a9b07d20a4c46a85170986151c2358cf3092e04bc2658230825f1f4406880f71036306c69180a3020206a460e8a7f19d23094097807900da18bc28c8c671ff22c4c4c5821b18ee27540d2883d12dd04be7998ef101ee05f41018201026e06746a68cff03963fe201dc9270cfe2562005c00b007603dc06880d681b3240406881bb128e1f1c6db40d7802a0024814881b00f201b46128c1f1de236940c08c09025e33fc4a580bb90fa222468440a18032019201dc00b002a0a940174037a07a14cc106402b814226ea005c29301b20f9401b800b1a1e137427385111bca11f401588f1128e0cfc62e806b1de205aa015c2ef106a00aa005c03b01b20f9406b903d0a62002c1e7892d05960ce2005c0d9153a035c298903d121a00dc01d80bb07ca002c0358ee302a220dc49d8f75207a2a74486867d002a0bdc1e681db03260642005c0d9153a035c298903d121a00dc01d80bb07ca00540b5820b1eae316c1b0894703b6002c19c8f750592213c48c837306ca0542005ca9d0a62142c81e890d017619f41f2801505f20f3449d819303220b2c4be8a07087a21ec00586a9036d06460a881cf116a25ec65e866e81af036401b803b01ee005454e83e5017624342a38cf3090e064403583e5153a151c2438cf3121a02ec33e801501ae24b4426884f1a8229c40ef81d881af0f9454e8547090e33cc48680bb002a31340ed81d907aa035c1b1800f02a20b34538419182d62bc47ab8fcd18b6251c4788c4d03b607641ea8abb0321076633e82f9066a24ec0c981d9039e3bf44268a171d7d076642589810e661b4c2ec4193903a1ea441185970e01064606b903a81770f9454e8d2b0fe224d46b18cb9017628440c882ee807700dc06c83e5196227347ab8c5b128e23c405d8d0f0a7637941b0803a817734ac54e890d03c2024e6798a11050620dc4198150806f036454e824103b203641f284eb153a09042a38cf311be125c2358173002a03dc47f803704761364035807900da0b141b588570b42064c41288270baa152404986af0da63bf44f9824718a22f444a080bb111203d40808e72848f1f8c09d88ff1c9a363c5558219155a297a120d03d0a6208320ecc4eb07ca151c46f892d0247253c1b5403782e60f9400a80f70276048c27c903d0a6210441618037214a05f201bc7e3027623fc5788aef1c1e39346c78c3708a209bc55581d914ce00040ce821301ea2ab401b814901ca1c6c4b186c2824705cc27583e5002a151c2358cf3092e0d5c11d806b024608fe89a836a82470b14196902b024508ee3f1813b11fe03dc0be8aef15e639346c78d991556076410c8f2502022d3438d83251e56322c5c58c2f093229940e088a31e0105ce275890d1a5607846798a1111be34ec4a7828281b3005454e80f7008204e44048af115de2bcc7ab8fcd1c1e29fc62d8c0901b209646a9888f1296251c22c8b9d10fa240c7578c6502e613e46b384111ca6070c238827104d21d6c3f2869f0e1e263477a417392061fc433e88f11972089c4dd80a50b2e10ea06cca9d07de13ac1b588cd128e23c4481867d0fe2166448d8669014a036423f81730d522344507891910ee3bf449c8531066d004e3588012846f0f1400940398072004a116c3670025065e0cb8012844b259c00940cf819e004a110c6e70025055e0ab80128433124c0094215872e004a105cc9f0025042e0858012840f2fc4009420591a6004a0fac893002507be366801283db2ef400941e99772004a0f3c58d0025074e5a48012839f081c00941cd9242004a0dfc2d3002506f611680128377304c00941b991d6004a0d5cda1002506a660b8012834b2cfc00941a39212004a0c9cfed0025062e59b8012831328fc009417f898a004a0bdcd39002505d6784801282e7449c00941719f8e004a0b7cefb002505ae297801282d3403c00941679332004a0b2cc35002505867f5801282bf181c00941238246004a0adcf3b0025055634e801282a71efc009415191d2004a0a7cbbf002503de07b801281f303e4009414d8c22004a0a4c795002504c63c980128243152c009411d8f0e004a08bc5dd0025044e3c18012821f1e0400941058ef6004a075c0eb0025040e2f280128203178400940e781ce004a07ec54d002503ee2f3801281eb177c00940f381fa004a078c559002503b6079801281d3153c00940e58aae004a06fc101002503563c6801281a31e3c00940cd8c26004a05dc617002502be3cc8012814b332400940a38c32004a04bcd4b0025024e2bc8012811b1f5c560408787060dfc15882bf06922cf2038c3ef09d6038a030c013002a0a4c030828901ee1e3c8354069810a002410140658c3a004a02ac0131b9e3694038825a80a7004c2a6854b1d01013e1c18de5162d012e0098a41029a28445068a3b12fe15ac0e488e9081e1b2c4b44049956634f2023c01307be0d641ad8357071a2a9c1c5800f11ca33cc6f2884b068240d4207403187be39c46f2847d04fd006e26c8cf28027004c15180310036011c03481bb1206328a00ec71b1cb5006e00982a3006201a400d81bb008e27347ab8c5b009e225c00e8944807734ac02a401d809e012400d81bb112e00c40348047139a2bcc826803b002a11e40418329055a42cc7ab8c5b1e4e024c78b813b1fa2)))) (q (q (ReplayFast.packedGroup 6 0x300c62d806b1b3a309c0234063907e217a02dc0af0042348c03285490002251c62e8c5b1de236740c28c2700d6011e33e8e988043011c010404d992e3cc4051404795e22732010c001015e306c613873d15e2010c33e818500d6020c2488aa107ca2f942ec8db50da61052001c003004100d647c83a3031e41d2010c14b0ac1005e23e8df28017058c494400181ae04f402681930016005c020800101c203e407b800781b624641f28021125a0b1c00d83408003005c06b813d002a002c0c9800103a205640c08185025a01e431780070a32148c03d8bb317922ea46298c5b1a4600d4415882d0b22011c2fb80a302623cac796870f13121f8437540478d42043c4fb81ec806b064c00b80d70002061400a8181025a18bc03d8c531b0a348c7e681d100f2148c5d48b3900d6010409e83b1009a002c0c58047006a016a023c0d70326005400081d1030a01e40c0812d0a462ea400b862f00f6314c691800b0316013409e8041076201ac0238c5514fe34244a881e5021e23e4009405b87ca22b4031809f004213a406d833b078e06dc08c8d6a808f01ec6298d851a463f3459c83e5111202ec0c588ad00c6027c1a0833b19e60bdc26c9033006b02bc0dd80648003035c0c98017008204f400a804d00162bc45778af31eae33a47e68d231b0a383c62d894b128e1cfc03d888911e223cc1d18b9310622cec0008003025a062c06380c90206016c03181c5004206941924001802a18bc000402187ca13a401a82f7016640cc0234001972a2e5c0c988891b32035c09e8015001600040998d690b22032c05180650bee00844fb8a2d1392272c101400190622e545cb80370002164405a80cb821e04c476b8f2b038a1c3c3f08b30816b028c2fb87db13ee41a43af8a2d038609bc4b084ff1ca5003e0b1811f001d00de5c98b9719fe062c0e090690bed005e06b813d002a01340058193002e038407380f901ee0fbc274829d02f6309460f8ef11b4a251c47880371a5600d462680b3008f011c6b54037806e3d6a00bc0d7027a00540c9800b03be19f454987f1016a3dfc0c088090256461400b8d2b1ac619bc1ec8769117e03740af40b5801604f40c9801501ae077c14e80af0fe219f45788f5719d2348c62d80a300ca252c4a385db114a21f444480bb11e219bc3348c2b172e166c0b680b50bee1a8c35080ca83bf0354004817b03be40a46df8c2500f202ec778857281af035c07b828883c7145c1ed888505f20d6448c8517110a0bd41ad84871dc620e20ddc9f501f628b474581ba81af002c0c98015051202bc09e81f30526060400480d702e6030c57641df801205ec0b98c1f114a362a0b0c82f11ea04ec07a80a317b22f447788b251c9a07440be821903be104c03c85931766001c57b814b8422069209ec0150016064c0f1814b02c204f4057829c8297039c07b829d00122f5453a8c1f0c5e36940a5413d827605840c08af115de2bcc7ab8ef1053a33a46918e0f1b32316c23281bd01460d7c0a58947027a222408b81010c820b543178c89035e25844e48dd71ca5008e011837c83cb34242b089871461078e00a800b0326078c62d8d9d03c9078e0a581e303e7373c60f81e582f60a4a0f1c2df03c505ee004817a83c708b418041df91ea03d4326408d822e1f5c4fb808d16c9076e78a8a36835f317464d8947145a23fc505404d8016064c44b894b18ba31547998d9514fe005423c808306520c9c0ed8fbd0732276c4af8c0301ce03b407c80f705822ccc59c85231d4e01340d781fe83b7064c44b894b18ba00540418ef1001206140ecc0f70539072e06a8dbe83772ec41f941b792323c1a0c9d0b50d2e005400580af01ee0024092817b183633a46918d850462134475a822503123b9c1268ea302e615842548761018e07920c8c81910361f2408e8324827b04f44a5417390363494051414b9296251c444818c806f18bc6a9402b87be147c16182ab14e1005e095813b230a1fc433e891b0cde20a42cc802a8017005c00580370d2e0a2409bc015001204dc07380ed029601b43178de91aa6316c6ce8f4906f21c1c3e4811d1e55052e09c8f5b1baa374c7ab8105023a1f3c0f141378272060406b8dcf1eae041408e8c1f18b633f2097c34700c5005e00b800b006e1a5c091c0150012020c23c8897005e052c53a89d9130a048c5448d2b126a0b6a091c0150012225c069c7d508c500de005829c802f002c34b801500160a74004801701f200dc1c88093951205ca01bc3e504ea036c48c8093006e3134007836b058a44d2049c3e509da09040918546802f00bc14e8015001213b425c8017151234ac0f0893502e624340494017802a0a74004802f0972005c53e87d5184a333c77883b1013e08fa04ccd2300c902560d0871b040500ee16a8e9a8017002c01d80d101ee0054024c0090c1500ee85a800b112e03dc04a400b8076002c0248015024a0a4c00480d101ee034c40d404995360fec7ca403b802a002c0928a9b07d20a4c46a80d11036307453f8c1b1a4600ec28b80f700ca028c07a812f124a05cc0248d3d0132215c41f8e14825f002c1f48a9b0076049414980d101ee005446a881b1836348c05181010352019460e8a7f1832363c6128ef119d204bc751824f19a204dc0be806d03e6295c2918bdf175220fc2b0413781a2334407b824d0202) (q (ReplayFast.packedGroup 6 0x316c6ce881b1032047408290908073003c07b8b0e805b00540088007001e03b40738083014a0024009802e8057309462e8c2d103620646af87f511e604742f840138faa29f46e98c1f02662fa2008c007001e03e46898001001e03e407b800700221244038905500d9004600880a5000e288c02d4011801e03e40038d13014a00b4004800f01f2038400380f709ea237c0008013150a34ec0088039011629d4106806d005612ca016c00f01f20f7c0008007092a02ac6f540138002001c00780f907be03dc01640078026003c07b8079000e029406a801508ce0024720400780f2001c04e80d5001e03dc07c8001002a13a42488a8f00120fbc14485470272359c6ea82c300d62f9204ec001000e003c07c873d02ed01e600780f700f20274052801500120a240418a74814b0764007409d80f2001c0078001013724d404cc0f701f200542748a8f07c234ac041829481170f7c242848d19c6137c28f8357013635aa03cc00f01f203dc003800100cf0f7c2748a8f1a564082003c007002500de61f8156800f003c07b8037002a003c07b829d000e020c0858288800f003c07b80f9053a005400480e10722001a007c00f002500e6542852900ce01e43d28f9919822684400803880cf3514270848512fe0724036809d00cd01e653d874b148225cc1e0406d950a1ef4031c56b13d1004654280110f4a3e6466089a10ffa00e66ae81c8802324d4008851f09e625d453d874a80232a1408d801104663512008ca7b0e962d74520400f80c6004400a8009001e12e4114802e801f003c008800100da13b400a8063001200e40418049030a1de46e78f57183e316c40c87f50f8601e4695851b00f720643e7819122fd01e65208a11141e2ad466089b08073004403684ed002a018c004800f000200e424882891012373c60f881910361f0c3bc8a7b0e96087c1ce406d802a018c068804900c6005400480110002003c54284910b6e146c017822b1982089c103406380020044007805f04520054000873d0022003c017806d00c60a72036cd2b09d60f840369133103a1ea450889a11495018e0008011001e017c09d8063010606147ab8c5b0f761fd45798d9915de383c5788d231f9a33a41058947004623d40c6811302921c441928b57038a1f7c1358271047a1284108835506fd008e0e98fff014601942818711032a04043598b9302f2008c2b0406d9a5613ac1f088792265018e0008011001e017c39e8229157d017e39e8a850fe219f4414843b0f3e165c4d09183188a088c50680a4801f003c0094043841e0f7c204400f801e0044021805b8512036401740438526003e00780010086004400a800914fa30947788f7f0b6e134c016c4ed092203bc81e8241004325d40df400f853a32c4000801100861cf40108015010606147ab8c5b1abe1fd45798d9915e2348c7e68ce9152e19f400790630b4e2fb47578b9717262e640168779175e1ef44b9853b00ae21340e7402d80ca028c7ff80030bee3a6c35186a10e4a183a007c00100420cbc2408ab50a6209d41ab83e111b20f6402f800f060e166401640218922022c19740118002085c0088021002a020c14e804d802a03540048cba804300440108015053a15bc1444021804200540088001053a0354004881b1836307c6918da500ca00e410e883f1b7d00e65478491002a24d469583e506c2115408d80b9051100de51182888043000400a8011053a0354004881b1836307c6918da500ca36fc4a385a710b2018a009c001042d00460008217002200dc0098015015e020c6018185110222345788f571a46316c0518947114a00f4615864100720a4a009c015002200dc0578001002608a4294804d128e252c0238020809b02bc6298c5d18b6348c7788d9d014606043218df50525004e0008011006e200c00988f1015e2a3c28d8ec313e6011c51980210dbd011e26184d107de038a009c011015e0004009894718a631746918d851de2028c0c08185018601e403685190a462f245d4804d008e17da026c82d1152158435e8a2c808f1d343ae8cc1031205da01bc0370029008602388590041011e452804d1b6100de00880af000200dc0418c03030a22044468af11eae3bc46748d2318b611940518065128e22945ba8eaf18be322401e8c2b022e06bc50586bd057900de0578001008e00dc09d8161139a23ec0de806301322bc201bc04711e20044000805b180606f4035812b027200da02dc04700220004152885909222a3c47880af0e7a19f43f8817710521344712815300421da447b8d2b1d85011e0008011128e31747788809030206144e683b1230a01ac01bca8f07ca34ac8108be507b200c4257843109ed004600880148043018c42f8065107a076a008c01100422f3c1494021802202bc0108d23014601942ed8037010606146e78f57183e316c4a388f103ae011c0048cdc808f1fcc33e866e806f152400080371eae316c4a3894b11f223cc0314037800206040c280c300d62bb406c804680430044057800115e2314c0c08185128e252c095808311e223e448088f315da217c03180c1108201945ec8b6306fa0fbc0f14011802a32c405780211a4601942a48ce90002016c47c88f300f6020c6018185021620fc2818aef0e7a19f45c98e0f0b9e1764001859b015a00446b4803680f7152400080631296) (ReplayFast.packedGroup 6 0x4c0248899003e01848ab8af31b9e3d5c7358c1f18b616fc0a68945102623043e481ee80c3007c016805b0072004c02481070131007e000800f024a00b402d80390026012444c8015001202140c28af31b324134735860f03ea018400f8473027200040048085030a2bcc73585bd0af616fc7ab8c5b1b9e307c5778e0f15e2348c4a2806308b2156c48240638002055473b894511e207bc0828168803f0004004801e80c3012454c84e907c234ac899854706ae284423584c104a20c82024ca99092201c46b384f112ea06cc03140138072016c274800f024a00540048001010a00b402083e10092039c0768013009b124419880ee8093003c00a80090002157453e4039801e049400a80090002035440d8c1f1b4a00e402680ed009235a40ea894711e615c2024c0ed01ce018411b87d5024a000400a808502160354004881b1832363c016880d1a320a0427f80a48073000400a8085001e0354004881b184a3bc47ad805b005a019c01c804880c30054000808501aa002440d8c251e6608040e281c100d230646c78c1b1b0a00b43ea804d01ce03b41168de900c23c041404061834e107474f8f2a80b716dc007401f9132007a029c0f7001e013600a8001010a0132007c02d042e0a740078015000203dc13d400f84620004016829d002a021407b8053052604e40be8aef1b662bc46748a2300b60184275807109f2359c208897509e2066c36a806b0ef2003c49f805680d7093c12482110426029426a844317362d3c8ce40618002005404280f7027205f45778db31c1e2bc46918ce9005a02bc11b8465014602940e18501088609a41d583b31206031202dc053005a0a7407b8001002a0214511813902fa2bcc6cc806100b608c2030c491154200540388d6712ea13c40cd82030e06004451e89ea80b7000404280f7027205f47ab8c5b15de383c5788d2319d202bc03d80a300ca1c342da894503de18fc0f5906880a700b4550829d00c20a4c029806b00c208dc05780f7005a12440008015010a016c0f0817d1ce22bc421f8ce908ca0292035c02d15420a740308053015e0a4c07b8001002a021403587190e1a07c40fb808b0886025c09980831e19025e07b800102fa2bc45798d23010601942d88ac2811708dc23d80a51722132402c8af6810703dc045800080d700b455083ef09220a740308053046e02bc14980f700020054042806b15e22bbc5798ce91a4636147078d9908ca028c03280a501d210fc0e184411ce207ec810819b207a39fc4ad8a37145a08d44fa89f712a209a2035c02d1542124414e806100a602bc14980f70002005404281d102fa04ac096808300b2026c27c903d0a5a025c07b805900d632845948b07046e02bc00080850fc207140fd826d0336067473f8f2f1ad2256c2238a37163a298c64b858313ea3cc40ba8d0881370fbc0189020810700b4149800107de2a84248829d002a021407b817d025a07440308053046e02bc26184c9204213e481e80a50386111c04e8083013607ea052cdf1171e11ea04ec1c50fc204ec09580af01ee0004042809d03f62c1c5828d231b1e2c9c0518a670af6176c4788cb4813b1a8c261812d027602bc07b8001033608d473f826d12b62ca459581cd0b062cc2030c02d07de124427583312041014e016829315420a7410b802d09220184381852b002a0004030870d0e3202bc07b802d013a2bc47ab8ce91a46361462d8175014601942da815b128223e41d18f1300a631945168fa30c7d027600a800100c21c3405780f7010a07440be812d013a016404bc0b7012e2c847988064813b00041f78015010a03dc0be80610e1a1c64057802d0922130c26484cf204213e481e809d038607ac1328e5321ba0acc639901116350276000808501ee05f409681d1015e020c0fc809b960e022e6748d230492053c0324083898602bc0cd8d4d046a39fc3ed89f712b609b43958a2c80c303dc0008015010a01ec0be806100b501ee05780f7000202145788af319d2348c6cc84650146080c17e8201033e070c0e081c503cd018607b8001010a04b4030805900d62c1c72b82fd138101ae05780f719d2348c6c28cd101463be44a84061825a02bc07b8001010a00b426484cf169a2c1c6918d8502ea028c03280e902420ee4632896d145a27d44fb8950805b01b4092802d00d603dc0008061026e0a72016c06b01ee00b403d8123053901ee016802f00020054391806b01ee03e444a829d01a6024a03cc0d11ccd007e0008085030a2bcc7ab8d99209a39ac62d820303ea251447b801e80db0184000406b85da0002016c01500d600b414e406b800203dc29e405f90c630aa02dc12b230a0c7c24384e3054a2a4c0f0402d8002225438e81ca80571d2c425815112ea25cc4588d67066643d435640118022003c3d489a1118a143c6b38ab51a6500466878417090225fc6e68dae801f1d2c4ba89731ace36bc5204007911a240c07a87111ece2d5c1d7849f0411000600780f9000e344c00a8011001e03dc0168001051200248ab8dcf1eae307c62d87f500f50006016802b0022001c00780f70002017c14589030a4900b600380010056004400780f701f200b401780398012020c53a809a805b2a1427a873d0f5e255c083807d071100ae00780f7002200b401c8287120203b4041800900563bc40c190b1128e))) (q (q (ReplayFast.packedGroup 6 0x85c00a804300ae01f40098009002a034400580df003a08140b982071036220444685db11e2023c4798c1b184a0e8c034802f19d23f346918f331d1a3ffc0268e9b003e11b428281c31d39016602c8015002600240058897010b0814021406d9b561352005c04f00160492016ce7b1615002e021800b1202004c3ea82208043050c1814005800a4222005c0590086004c00588ff0fa20882005c01d005e004c068800b01be0f9400e8c27002a00240068c1b183e30740b98ce91f9a348c6d28a7f1ffe01940ba804d005a124454c80210a8e130c6878b09049e10fc1fb88470701008600a800901a2309c60f8da5183a29fc06f8c1b19d23ffc6918175009a00b400e8020805b22544a0802d0269013606f86c48017002c00e804187ca13ac026400b8086004c068801d010a13ac1f288ff001600d481e809f090e01041558055066d002e1f288f111fe01b4005803506b6015404f88df226a20e2042c01500120e4400a83c90019020e0808082806f035451b80df010a3fd4112401d80b2007401b8012810b037c7d1824e810705043274059824a013a00ec01d0085007e1bf80a3019205e200ec04f024a020c00e80af09a2037c00a8033011235bc02c848318a6317462d8ce91f9a348c6c28f33049e44447ff900b2116028c51b8ef90d823cb44ca801f0fc2263c38685830dd5020e021800d002a020c00e80df015e004c00480bf103605cc4fa89f713f2306c60e8ce91a46361453f8ea3049a093c0ba8a37018e067c2fb8bc9170a101c5c4896d110600b2041c01d09a2010a040c0bd0199000600080fe80670004019407d80020242006c001001901ee000830a80eb00040cb406f80020b5a036c00107b901ae000810880d300047c840678002061a031c0010229018600083f880b70004054405780021a0202ac0011951014600083f4809f0004148404b800226e2021c0010535010600088c6807300041f5403580020572018c1210e3216fa015c08100ea33fa00ec0010536000414880010026005402880d5003a04946138c1b184a02fc6748d851e6627d451b8035007200ac4808bf911161adc6058c651f46092c127821101e633fc03a81c103f500ae0008039006a0054009805101aa007409280bf184e30947998041091e23fc5298031005602246ff4041824a22640378031800201040ae8e710a2200c201cc001002604a409240358002004c092801d01aa00546138c1b1b0a28dc02880bf13f227dc4fa8c1d14fe30646c78c1f1b4a36743ea8e331dce258456f803911fe23e401a8a5301223e940e2889508e20e4c570403992823b6443e89cb0a0a1a3a00ec001053608c40008013002a014400e890118f500b6238894c805303ac67f401d80020a6c00082910002132426780af002a00a401c801d00260494028802d005702bc6138c1f1cf630947998c190faa0224015860f033100760008015015e11e4009812500a2309c3ea8897183e31dc00e8e7b131602440158e9a803b1f8c47f894118a231546d28d8f14fe02345338a6510d6262c4fa801d21b900e605784c30026049401c806f00830004248815d013e231c65480428073000426183f5007240f429882c3118e32a419b82f7078604446b540398002004c0928aa50faa130c1fa854719e60d5c1ee81aa8053000400a84c9099e02bc2828e9b024a00a40098051184e307c73d802b005b01bc019402b811222640fa83a3091d00a600081250a0a3a6c057802b00520a8c37a87d5035607541d1402b8002141474d8015015e004c09280510faa06ac6df88890745004e00082a28023074c505400f87be0ce41918d6a800301b4016801300722a640088125008213b4007800101f200540048155010a05ac5788d231b9e307c7ab8c5b009622644a288f102fe15ec02787790056284455a8a0d1476054442789b11a7e27a43a2897f0e61013e40987d302d1012e0258779009d012e016849100260104276812500722a64007802b147627a451e8a6b14da012a027c00f0002004400a808502d6373c60f800910350106007800100220054042816b1b9e307c00480d1103500e601682170072004c0078001002a021401782e902d500e600a80110012003c00080850faa36040b54011805a085c149800f0026000400a8085005a05ac7ab8c5b0072010444c894511e2004401e829c80232a6469588d11a8e004403e8a0d085626844cf87a91072213402b4041853a00b400980390082003c0008015010a05ac7ab8c5b181200b400980390082003c0008015010a05ac5798d9915e23f3407c804f04160524089888b10fe1adc192870d038a07ec0ce8243010d013e0078001002a02140b58af11f9a03e4016801300720104447813915e636645778e0f1a4605d403280a301d2013c43f85b51062021c265805304520122029c103038e41a2027c00f00020054042820a809321fc35b8831172e2cec09785f68083124454c8abf08aa351c1a28a0f082d00e6000800f002a02140b58f5718b635bc0008041001e0054042816b15e23f3400980f9005a0f94248802101de130c0278d0e8043008481e4013805a004c10b401f9a1220c41928e530e1a183a009c1b9001f004c144800f01a202c400f8013002a003c0048001005e206c02a8c1e803f014c1448013802a003c0048001010a00b4092805b0072) (ReplayFast.packedGroup 6 0x1946748fff009a307c6d28c251d1a3f340b9817501d2003c00b8c09128e08140248c9d08b2040c67f814300a5005e009800b000e018402180df01a2002440d8c1b19d23ffc6c28d2302e6124422a8035126a130c8098b0913fe062401b88a918be3204505400f8026002c003804301be0344004881b1836348c032812102ea05cc24887d315f2074c0d4810108aa3b84261800f10fe019a007c01300120dd45fc802b0319001e00b8d130016004c0078043003601f40038d2b011e0092003c00b0026001c004800f112e11e400b804301a2206c60e8a7f13b6006c03e87d318ee26146128f330082307c6d28c1b1a462a24010807f128223c47488e75141e201436d80271086258c00e4027802623ec068818d0052059a010c0130016003c0038479112e005c021801b00fa1f4c63b89850012034440d8c251e66010460f8da518362a246ff860f04063c9404a819d03d23cbc4a088f111f639d44ce89f318d62dbc57b401b8026003c0448007112e11e400b800901a200b440d8c25183e30747998e7b14fe37fc2de81f513b2276c4338027005d001e00b8d130026005c00780090086034400d807d0fa6204c60f8e6f1b4a00840a3803d0c9e020c73b8013001203443e98813184a3a340a390cf183e39bc0d1800f159e3ccc0038710804b004c00480d10fa6204c60f8e6f0106051c3278c251d1a433c0d1800f1b4a2b3c79981ad004a1fd44188007800e01fc0ca40218026002c2758051150a34ac899840b0219006e0218017001e226400d8021007a4004009800b001e005c00d8021008600f4044889901a2002440988c10f861f2446f836b089e251442b84f918ba31545678e6b0b7a00c421685868043002c27580511a5600d449a8b192265006e009800b001e022444c804301a200243e988131836309460f8ce91e663a3473d8dff0c1e085403b8f2f003613e46958147186d006e0058013001e00243078051008637fc068801709d62a148998547092e11ac0368b4d01d6093200bc013001e002406a81251036306c6128c1f183a348c7998da514fe008423c8897073227644ed8041128221844af801b002e00cc0c682d5172631bc017807f02ce33fc2b08080805f004c00584790012017200bc00b0026002406a881b183a29fc7de847913b6307c73d8c251e6630640448017042a16fc792860f040610a40538ded0f92040c4fe8b5a8037004c09280d50012206c60f8da5112e250460e8a7f08f227644308c251e6601041cc8c1b1a4633a400d8033031a23d4014883108ca01940b380190329006e009800b10c2309479984790082225c60f8e7b00120224792860f003637742de40218026035409280091036003c0218d890066008401e83528043004c005800f024a0354004881b1b1200cc0288c1f1b4a306c6c28d2b00422504478802f090201d455a402f8026002c6958a8f00a203540a240218026010c06a81250012206c60f8da5184a3ccc0108041005e0d7c281404180260024039876e805f004c06a8009005e00a40808172805f004c06a8009103630947998c1b1a4633a40148cff03a6119403f81950e210086009800b00862a3c06a81250012206c60f8da5184a3ccc60d8d8519d211ac2368473063a151c261806900b1006e60f8e7b03ea226403b816f0052063200bc01302f6307453f8c1f1cf6309479980090112226c30782030e2e08547de8de2801f004c007801b024a005c00680790085005e009800b001e010c06881250012006c40d8c1f1b4a39bc6128f331836348c00b84eb15120fbc0a387d3120619440d18083004213e42a38657002601140688941111202ec42e8029014100860098125001e010c068801b002e240c3e980091036307c73781470ca200bc0d18c251d1a369448280211282222443e8e6c805f0f24009401b80162a2403884911ace25d44668d60802f002c0498040801f010c0098017001e0354092801b005e240c7338056805f002c00981250012337460f8da51cde30947468c1b1b0a035411c8941112a21f401981470fa6068c10c90cf1d5e3424644849d14160c9405f8905099e140474d401b8026003c00b81250012337460f8da51cde306c6c280d50036240c73380328037002c00981250472250444a887d0066016c0a387d3034608643288eaf1a1215ec64485d70d8e12743a386db0649005e009800f0012049400980d51b7e002c695804b112a00bc00d806e801f010c009800f0012337460d8d85002e002c0098491151e03541f781b5008e27a44ad86c9145a10544f9834119f2016c3768744808f002c2488a8f07de25fc4cf8e71081a40841618d66802f004c0058491151e03541f781b5002e27a44ad86c9146e10540238341067214544398f9a802f002c1f7897f14de39c4071400f87de012c00b806300f6003c1a0835900a901ee031804b07de121467184df14b5005e009800b009603541f780091a562a3c023849101c639c405f897f002e339c6fd89f31afe1be40ee402981e600a2034ca37084a2f02016c2fd005a00c2033c0df19d23f346918fff02ea007a025c00b058a0b1c161804b1a760c7a02cc1fb049e092c0e080f31e5d00be1f2806700f5009e5c0896e8023002c1f18010803b07a4066400b809e002c00980270249002e02c800b002a085c00e889900260024042401d80b2)) (q (ReplayFast.packedGroup 5 0x3094799888910fa02ec7578b931d3611c40e18b4d03fa006487e40018026002c00380df01a2000c004881b1836348c0328ce91ffe013460e8a7f183e36946128f331b0a22540748bf902b623c400084d103122c248888a0b190e101c28c84710009000e02180130036001c007800901a2037c04784d70006204c6128c1f1e6636944a2801d068e0d242818711007e0652001c013000e003c00d80d101be135c04780170f921f3c001894518a631746748fcd1a463ccc56780650146004400f807302e2084461d850111dd007e00987cf0f92001c06f80d10012065484f81a10d490046009800701a201343e780df09ae20bc416834901f6033c1be801f034a0c3c01040038026002c3e787c90fa6001c007801b01a2037c26b808f002e220444680111062140c5bb8b97172631ac4cb802300ca028c2fb834700061ed45908e5316be418a011c01301a2001c5ec8f31164a13bc0268e528023004c007888d11021f3c3e480070036034406f84d7011e005c00483490022132c00e8bd900ca028c07d8023003e01fc039831d1bd235342b68e9a8047004c00383490f9e037c5838b0b19d23f345b5837d019e0c440d2802184c20eb200fc0130f9e1f243e980090c1e06547fc8bbb0d4a163c072812719fd0076009800701a2037c26b80091e662d8c567837d06220c6418d83af027e2d3200dc0130016005c00780070072010c06880df0036306c69180a30bb600740198057006a24d4809866f0cda1fdc2cd859919820c1c2408c14803b004c0058a8f0086034400380df0036306c69180a319d23ffc0268c1f1b4a30947468f331f9a34ac01c800f00121f4c0e9801d1a1a251447888fb0c8a007c68f908b0686130c122836c803f004c00380df01a20024418801f1ca611b40e18e9308950076009804301a2001c06f801b1836348c051810103a630947998fcd19d2005c0078881111a008c01f85028037004c005804301a234ac01c8009102633743e187d3196e00d400d9012802f003c00b8043002622640448009000e06c406880df045e023c0b284d7128a04847fc8c5b1b3a204c4608538802f004c005800f011222640038009007234ac02180d101be34340b280fd002e00d449a901300361f0c4098c1b183e348c6d28e7b014625142de88a500bd006e0058a8f1d86116c5088d0f2265005e009800701be034400487d302de204a008c01301be03448478b5916c236cc591824d04c2097c614400f8016004c00380610086037c06884910012206c60d8ce91a4636147ff800f001a016c3108af913fe13440c480370022320462f400f8026001c02180df01a2002440d8c1b1a46) (ReplayFast.packedGroup 3 0x2a013c09280130012000c0008043002603440358e6715f2225c00640018086004c00180090002225c10240018016004c00380df01a2000c004881b1836348c0328ce91ffe013460e8a7f183e36946128e8d02e6000400687d303a6040400289410c8a003c00c8c370b3a31dc4ed844d108600ea007c013001600040068009000e000c06880df02e6206c60f8da51836348c0e98101000a250432288fb0fa601946748fff009a30947468f33169a375c2ce8e53186e03c441840058026001c06f80d10006002440d8c1b1a4601946748fff009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688616 : (runProg 6 (evenMask 217) (s688616,get4 s688616 0) p688616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h32 h40 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z590 u16 16),Z3120,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u25 Z1256 25),Z3724,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1912⟩,⟨⟨Z156,Z2635,Z156,Z156⟩,⟨(R u80 Z760 80),Z3262,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u96 Z1427 96),Z3865,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2063⟩,⟨⟨Z267,Z2796,Z267,Z267⟩,⟨Z980,Z3424,Z980,Z980⟩,Z1570,Z2221⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z2996 u121 121),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1120 u54 54),Z3569,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1772,Z2337⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u80 Z2470 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z658,(R Z3153 u121 121),Z658,Z658⟩,⟨(R u25 Z1296 25),Z3762,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1955⟩,⟨⟨Z182,Z2681,Z182,Z182⟩,⟨(R u96 (R u80 Z822 80) 96),(R u96 Z3309 96),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨(R u25 Z1459 25),Z3882,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u41 Z2086 41)⟩,⟨⟨Z294,Z2820,Z294,Z294⟩,⟨(R Z1011 u24 24),Z3455,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1595,Z2242⟩,⟨⟨Z472,Z3031,Z472,Z472⟩,⟨Z1163,Z3610,Z1163,Z1163⟩,Z1801,Z2363⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2526 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z689,(R u118 Z3193 118),Z689,Z689⟩,⟨(R u25 Z1342 25),Z3793,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1991⟩,⟨⟨(R u1 Z206 1),(R u113 Z2725 113),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z908 u17 17),Z3331,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1497,Z3914,Z1497,Z1497⟩,(R u41 Z2127 41)⟩,⟨⟨Z315,(R (R (R Z2861 u40 40) u54 54) u64 64),Z315,Z315⟩,⟨(R Z1041 u116 116),Z3506,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u96 (R u80 Z1649 80) 96),Z2268⟩,⟨⟨Z517,Z3056,Z517,Z517⟩,⟨Z1184,Z3654,Z1184,Z1184⟩,Z1846,Z2381⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2586 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z740,(R Z3233 u64 64),Z740,Z740⟩,⟨(R u89 Z1380 89),Z3843,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2019⟩,⟨⟨Z247,(R u118 Z2779 118),Z247,Z247⟩,⟨Z944,Z3363,Z944,Z944⟩,Z1536,(R u41 Z2174 41)⟩,⟨⟨Z341,Z2959,Z341,Z341⟩,⟨Z1082,Z3533,Z1082,Z1082⟩,(R Z1736 u33 33),(R u41 Z2295 41)⟩,⟨⟨(R Z562 u73 73),Z3082,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1229 96),Z3688,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z1875,Z2401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z604 80),(R Z3130 u57 57),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u89 Z1272 89),Z3735,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R Z1923 u97 97)⟩,⟨⟨Z161,Z2639,Z161,Z161⟩,⟨(R u96 (R u80 Z806 80) 96),(R u96 Z3294 96),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u96 Z1432 96),Z3870,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2068⟩,⟨⟨Z277,Z2803,Z277,Z277⟩,⟨(R Z988 u81 81),Z3434,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1575 u32 32),Z2230⟩,⟨⟨(R u80 Z384 80),Z3005,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1127,Z3577,Z1127,Z1127⟩,Z1783,Z2341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2482,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z666 u73 73),Z3164,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1315 89),Z3767,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1959⟩,⟨⟨Z186,(R u49 Z2698 49),Z186,Z186⟩,⟨Z894,Z3318,Z894,Z894⟩,⟨(R u25 Z1466 25),Z3893,(R u25 Z1466 25),(R u25 Z1466 25)⟩,(R u105 Z2102 105)⟩,⟨⟨Z298,Z2827,Z298,Z298⟩,⟨(R Z1015 u24 24),Z3462,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1599,Z2254⟩,⟨⟨Z477,Z3035,Z477,Z477⟩,⟨Z1168,Z3632,Z1168,Z1168⟩,Z1811,Z2367⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2548 u54 54),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z693 u16 16),(R u118 Z3204 118),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u25 Z1352 25),Z3820,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1998 u40 40)⟩,⟨⟨(R u1 Z213 1),(R u118 Z2764 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z923,Z3335,Z923,Z923⟩,Z1510,(R u105 Z2146 105)⟩,⟨⟨Z323,(R (R (R Z2865 u24 24) u40 40) u64 64),Z323,Z323⟩,⟨Z1046,Z3512,Z1046,Z1046⟩,Z1712,Z2274⟩,⟨⟨Z521,Z3066,Z521,Z521⟩,⟨Z1189,Z3665,Z1189,Z1189⟩,Z1853,Z2386⟩⟩,⟨⟨⟨Z139,(R u49 Z2590 49),Z139,Z139⟩,⟨(R Z745 u16 16),Z3237,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1392,Z3849,Z1392,Z1392⟩,Z2024⟩,⟨⟨Z255,(R u118 Z2783 118),Z255,Z255⟩,⟨Z955,Z3380,Z955,Z955⟩,(R u96 Z1540 96),(R u41 Z2186 41)⟩,⟨⟨Z345,Z2965,Z345,Z345⟩,⟨(R Z1090 u81 81),Z3539,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1751,(R u105 Z2308 105)⟩,⟨⟨Z568,(R Z3100 u116 116),Z568,Z568⟩,⟨Z1234,Z3703,Z1234,Z1234⟩,Z1885,Z2410⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2456 u40 40) u64 64),Z35,Z35⟩,⟨Z620,Z3135,Z620,Z620⟩,⟨Z1288,Z3752,Z1288,Z1288⟩,Z1942⟩,⟨⟨Z174,Z2643,Z174,Z174⟩,⟨(R u96 (R u80 Z811 80) 96),(R u96 Z3299 96),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u96 Z1438 96),Z3874,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2073⟩,⟨⟨Z285,Z2807,Z285,Z285⟩,⟨Z993,Z3441,Z993,Z993⟩,(R u96 Z1584 96),Z2234⟩,⟨⟨(R u80 Z393 80),Z3017,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u118 Z1134 118),Z3582,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z1788 u33 33),Z2345⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z671,(R Z3181 u64 64),Z671,Z671⟩,⟨(R u89 Z1319 89),Z3774,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1963⟩,⟨⟨Z192,(R u118 (R u113 Z2708 113) 118),Z192,Z192⟩,⟨Z898,Z3322,Z898,Z898⟩,⟨(R u89 Z1479 89),Z3901,(R u89 Z1479 89),(R u89 Z1479 89)⟩,(R u41 Z2118 41)⟩,⟨⟨Z304,Z2831,Z304,Z304⟩,⟨Z1020,Z3467,Z1020,Z1020⟩,(R u96 (R u80 Z1638 80) 96),Z2259⟩,⟨⟨Z502,Z3045,Z502,Z502⟩,⟨(R Z1172 u24 24),Z3641,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1820,Z2372⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2556 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u80 Z699 80),Z3225,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u25 Z1356 25),Z3826,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R Z2002 u40 40)⟩,⟨⟨(R u65 Z226 65),(R u118 Z2771 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z931 u81 81),Z3340,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1520,(R u105 Z2150 105)⟩,⟨⟨Z330,(R u118 Z2870 118),Z330,Z330⟩,⟨(R Z1065 u17 17),Z3521,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1726,(R u41 Z2281 41)⟩,⟨⟨Z531,(R Z3073 u64 64),Z531,Z531⟩,⟨Z1193,Z3671,Z1193,Z1193⟩,Z1866,Z2390⟩⟩,⟨⟨⟨Z148,(R u113 Z2613 113),Z148,Z148⟩,⟨(R Z749 u16 16),Z3252,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1404,Z3856,Z1404,Z1404⟩,Z2028⟩,⟨⟨Z259,Z2787,Z259,Z259⟩,⟨(R Z960 u17 17),Z3393,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1544,(R u105 Z2199 105)⟩,⟨⟨Z350,Z2983,Z350,Z350⟩,⟨Z1095,Z3553,Z1095,Z1095⟩,Z1756,(R u105 Z2315 105)⟩,⟨⟨Z575,(R Z3104 u116 116),Z575,Z575⟩,⟨Z1239,Z3710,Z1239,Z1239⟩,(R Z1893 u33 33),Z2416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z2460 u16 16) u40 40) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z643 u9 9),Z3145,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u25 Z1292 25),Z3758,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R (R Z1948 u40 40) u54 54)⟩,⟨⟨Z178,Z2647,Z178,Z178⟩,⟨(R u80 Z816 80),(R u96 Z3303 96),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u25 Z1452 25),Z3878,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2080⟩,⟨⟨Z290,Z2816,Z290,Z290⟩,⟨Z1004,Z3449,Z1004,Z1004⟩,(R u96 Z1588 96),Z2238⟩,⟨⟨Z402,(R Z3021 u57 57),Z402,Z402⟩,⟨Z1142,Z3595,Z1142,Z1142⟩,Z1797,Z2349⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z679,(R u118 Z3186 118),Z679,Z679⟩,⟨(R u89 Z1323 89),Z3784,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R u118 Z1969 118)⟩,⟨⟨(R u1 Z199 1),(R u113 Z2718 113),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z902,Z3326,Z902,Z902⟩,⟨(R u89 Z1486 89),Z3908,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u41 Z2123 41)⟩,⟨⟨Z308,Z2835,Z308,Z308⟩,⟨(R Z1037 u116 116),Z3495,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u96 Z1643 96),Z2264⟩,⟨⟨(R Z508 u73 73),(R Z3051 u121 121),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1178,Z3649,Z1178,Z1178⟩,(R Z1840 u40 40),Z2377⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2576 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z736,Z3229,Z736,Z736⟩,⟨(R u89 Z1369 89),Z3830,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2014⟩,⟨⟨(R u65 Z233 65),(R u118 Z2775 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z936,Z3347,Z936,Z936⟩,(R u96 Z1528 96),Z2169⟩,⟨⟨Z334,(R Z2891 u116 116),Z334,Z334⟩,⟨Z1071,Z3527,Z1071,Z1071⟩,Z1731,(R u41 Z2288 41)⟩,⟨⟨Z558,(R Z3077 u64 64),Z558,Z558⟩,⟨Z1198,Z3679,Z1198,Z1198⟩,(R Z1870 u116 116),Z2397⟩⟩,⟨⟨⟨Z152,(R u113 Z2617 113),Z152,Z152⟩,⟨(R u80 Z755 80),Z3258,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1414,Z3861,Z1414,Z1414⟩,Z2059⟩,⟨⟨Z263,Z2792,Z263,Z263⟩,⟨Z969,Z3399,Z969,Z969⟩,Z1553,(R u105 Z2209 105)⟩,⟨⟨Z354,Z2987,Z354,Z354⟩,⟨(R Z1116 u24 24),Z3560,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1763 u97 97),Z2329⟩,⟨⟨(R Z586 u16 16),Z3109,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u96 Z1244 96),Z3718,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z1899,Z2423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z591 u16 16),Z3121,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u25 Z1257 25),Z3726,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1913⟩,⟨⟨Z158,Z2636,Z158,Z158⟩,⟨Z768,Z3263,Z768,Z768⟩,⟨Z1428,Z3866,Z1428,Z1428⟩,Z2064⟩,⟨⟨Z270,Z2797,Z270,Z270⟩,⟨Z981,Z3428,Z981,Z981⟩,Z1571,Z2223⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z2997 u121 121),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1121 u24 24) u54 54),Z3570,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,Z1773,Z2338⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u80 Z2474 80),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z660,(R Z3156 u121 121),Z660,Z660⟩,⟨(R u25 Z1297 25),Z3763,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R u118 Z1956 118)⟩,⟨⟨Z183,(R u49 Z2692 49),Z183,Z183⟩,⟨(R u96 (R u80 Z823 80) 96),(R u96 Z3310 96),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u25 Z1460 25),Z3884,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R u41 Z2090 41)⟩,⟨⟨Z295,Z2821,Z295,Z295⟩,⟨(R Z1012 u24 24),Z3456,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1596,Z2243⟩,⟨⟨Z473,Z3032,Z473,Z473⟩,⟨Z1164,Z3612,Z1164,Z1164⟩,Z1808,Z2364⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2530 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z690,(R u118 Z3199 118),Z690,Z690⟩,⟨(R u25 Z1343 25),Z3794,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1992⟩,⟨⟨(R u1 Z207 1),(R u113 Z2726 113),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z920,Z3332,Z920,Z920⟩,⟨Z1500,Z3915,Z1500,Z1500⟩,Z2143⟩,⟨⟨Z317,(R (R (R Z2862 u24 24) u54 54) u64 64),Z317,Z317⟩,⟨Z1042,Z3508,Z1042,Z1042⟩,(R u96 (R u80 Z1651 80) 96),Z2269⟩,⟨⟨Z518,Z3060,Z518,Z518⟩,⟨Z1185,Z3656,Z1185,Z1185⟩,Z1848,Z2382⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2587 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z741,(R Z3234 u64 64),Z741,Z741⟩,⟨(R u89 Z1381 89),Z3845,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2020⟩,⟨⟨Z249,(R u118 Z2780 118),Z249,Z249⟩,⟨Z945,Z3366,Z945,Z945⟩,(R u96 Z1537 96),(R u41 Z2181 41)⟩,⟨⟨Z342,Z2960,Z342,Z342⟩,⟨Z1083,Z3534,Z1083,Z1083⟩,(R Z1737 u33 33),Z2300⟩,⟨⟨(R Z564 u73 73),Z3088,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1230,Z3697,Z1230,Z1230⟩,Z1879,Z2402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z609 80),(R Z3131 u57 57),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u89 Z1273 89),Z3738,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1924⟩,⟨⟨Z165,Z2640,Z165,Z165⟩,⟨(R u80 Z807 80),Z3295,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u96 Z1433 96),Z3871,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2069⟩,⟨⟨Z281,Z2804,Z281,Z281⟩,⟨Z989,Z3436,Z989,Z989⟩,(R u96 Z1581 96),Z2231⟩,⟨⟨(R u80 Z387 80),Z3006,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u118 Z1128 118),Z3578,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1784,Z2342⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2490 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z667 u73 73),Z3168,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1316 89),Z3769,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R u118 Z1960 118)⟩,⟨⟨Z187,(R u49 Z2699 49),Z187,Z187⟩,⟨Z895,Z3319,Z895,Z895⟩,⟨Z1471,Z3896,Z1471,Z1471⟩,(R u105 Z2106 105)⟩,⟨⟨Z300,Z2828,Z300,Z300⟩,⟨Z1016,Z3463,Z1016,Z1016⟩,Z1605,Z2255⟩,⟨⟨Z478,Z3042,Z478,Z478⟩,⟨(R Z1169 u24 24),Z3635,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1815 u97 97),Z2369⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u118 (R u113 Z2553 113) 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z694 u16 16),Z3207,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u25 Z1353 25),Z3821,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R Z1999 u40 40)⟩,⟨⟨Z218,(R u118 Z2768 118),Z218,Z218⟩,⟨Z924,Z3336,Z924,Z924⟩,Z1517,(R u105 Z2147 105)⟩,⟨⟨Z326,(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),Z326,Z326⟩,⟨Z1052,Z3514,Z1052,Z1052⟩,Z1723,Z2275⟩,⟨⟨Z522,Z3067,Z522,Z522⟩,⟨Z1190,Z3666,Z1190,Z1190⟩,Z1859,Z2387⟩⟩,⟨⟨⟨Z141,(R u49 Z2591 49),Z141,Z141⟩,⟨(R Z746 u16 16),Z3248,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1394,Z3852,Z1394,Z1394⟩,Z2025⟩,⟨⟨Z256,(R u118 Z2784 118),Z256,Z256⟩,⟨Z956,Z3384,Z956,Z956⟩,(R u96 Z1541 96),Z2195⟩,⟨⟨Z346,(R Z2967 u57 57),Z346,Z346⟩,⟨(R Z1091 u81 81),Z3540,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1753,(R u105 Z2309 105)⟩,⟨⟨Z569,Z3101,Z569,Z569⟩,⟨(R u96 Z1235 96),Z3704,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z1886,Z2411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z2457 u16 16) u40 40),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z621,Z3139,Z621,Z621⟩,⟨(R u25 Z1289 25),Z3753,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R (R Z1945 u40 40) u54 54)⟩,⟨⟨Z175,Z2644,Z175,Z175⟩,⟨(R u96 (R u80 Z813 80) 96),(R u96 Z3300 96),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 Z1439 96),Z3875,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2075⟩,⟨⟨Z286,Z2810,Z286,Z286⟩,⟨Z998,Z3445,Z998,Z998⟩,(R u96 Z1585 96),Z2235⟩,⟨⟨(R u80 Z396 80),Z3018,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u118 Z1136 118),Z3589,(R u118 Z1136 118),(R u118 Z1136 118)⟩,(R Z1789 u33 33),Z2346⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2506 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z676,(R (R Z3182 u54 54) u64 64),Z676,Z676⟩,⟨(R u89 Z1320 89),Z3776,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R u118 Z1964 118)⟩,⟨⟨Z193,(R u118 (R u113 Z2712 113) 118),Z193,Z193⟩,⟨Z899,Z3323,Z899,Z899⟩,⟨(R u89 Z1480 89),Z3902,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u41 Z2119 41)⟩,⟨⟨Z305,Z2832,Z305,Z305⟩,⟨Z1021,Z3488,Z1021,Z1021⟩,(R u96 Z1639 96),Z2260⟩,⟨⟨Z504,(R Z3046 u121 121),Z504,Z504⟩,⟨(R Z1173 u24 24),Z3644,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1828,Z2373⟩⟩,⟨⟨⟨Z113,(R u113 Z2557 113),Z113,Z113⟩,⟨Z722,Z3226,Z722,Z722⟩,⟨(R u25 Z1357 25),Z3827,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2010⟩,⟨⟨(R u65 Z227 65),(R u118 Z2772 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z932 u81 81),Z3341,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1521 u32 32),(R u105 Z2151 105)⟩,⟨⟨Z331,(R u118 Z2880 118),Z331,Z331⟩,⟨(R Z1067 u17 17),Z3522,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1727,(R u41 Z2282 41)⟩,⟨⟨(R Z536 u9 9),(R Z3074 u64 64),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1195,Z3672,Z1195,Z1195⟩,(R Z1867 u116 116),Z2391⟩⟩,⟨⟨⟨Z149,(R u113 Z2614 113),Z149,Z149⟩,⟨(R u80 Z751 80),Z3254,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1408,Z3857,Z1408,Z1408⟩,Z2029⟩,⟨⟨Z260,Z2789,Z260,Z260⟩,⟨(R Z962 u17 17),Z3394,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1545,(R u105 Z2200 105)⟩,⟨⟨Z351,Z2984,Z351,Z351⟩,⟨Z1100,Z3555,Z1100,Z1100⟩,Z1757,(R u105 Z2319 105)⟩,⟨⟨Z579,Z3105,Z579,Z579⟩,⟨Z1240,Z3712,Z1240,Z1240⟩,(R Z1894 u33 33),Z2417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z2461 u16 16) u40 40) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z644 u9 9),Z3146,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1293 25),Z3759,(R u25 Z1293 25),(R u25 Z1293 25)⟩,(R Z1949 u54 54)⟩,⟨⟨Z179,Z2648,Z179,Z179⟩,⟨(R u96 (R u80 Z817 80) 96),(R u96 Z3305 96),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u25 Z1453 25),Z3879,(R u25 Z1453 25),(R u25 Z1453 25)⟩,Z2081⟩,⟨⟨Z291,Z2817,Z291,Z291⟩,⟨Z1005,Z3451,Z1005,Z1005⟩,(R u96 Z1589 96),Z2239⟩,⟨⟨Z459,(R Z3023 u57 57),Z459,Z459⟩,⟨Z1148,Z3598,Z1148,Z1148⟩,Z1798,Z2354⟩⟩,⟨⟨⟨Z87,Z2522,Z87,Z87⟩,⟨Z680,(R u118 Z3189 118),Z680,Z680⟩,⟨(R u89 Z1324 89),Z3787,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1972⟩,⟨⟨(R u1 Z200 1),(R u113 Z2719 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z904 u17 17),Z3327,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u89 Z1490 89),Z3909,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u41 Z2124 41)⟩,⟨⟨Z309,Z2836,Z309,Z309⟩,⟨(R Z1038 u116 116),Z3496,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u96 (R u80 Z1644 80) 96),Z2265⟩,⟨⟨(R Z509 u73 73),Z3052,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1180,Z3651,Z1180,Z1180⟩,(R Z1841 u40 40),Z2378⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2577 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z737,Z3230,Z737,Z737⟩,⟨(R u89 Z1370 89),Z3831,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2015⟩,⟨⟨(R u65 Z237 65),(R u118 Z2776 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z941,Z3349,Z941,Z941⟩,(R u96 Z1529 96),Z2170⟩,⟨⟨Z335,Z2946,Z335,Z335⟩,⟨Z1072,Z3528,Z1072,Z1072⟩,(R Z1733 u33 33),(R u41 Z2289 41)⟩,⟨⟨(R Z559 u73 73),(R Z3078 u64 64),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1199,Z3680,Z1199,Z1199⟩,Z1871,Z2398⟩⟩,⟨⟨⟨Z153,(R Z2626 u116 116),Z153,Z153⟩,⟨(R u80 Z757 80),Z3259,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1416 u32 32),Z3862,(R Z1416 u32 32),(R Z1416 u32 32)⟩,Z2060⟩,⟨⟨Z264,Z2793,Z264,Z264⟩,⟨Z970,Z3412,Z970,Z970⟩,Z1567,(R u105 Z2210 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z2988,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1117 u24 24) u54 54),Z3561,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1765,Z2331⟩,⟨⟨(R Z587 u16 16),Z3113,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u96 Z1245 96),Z3719,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z1900,Z2424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2430,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z598 80),Z3125,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u25 Z1261 25),Z3730,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1920 u97 97)⟩,⟨⟨Z159,Z2637,Z159,Z159⟩,⟨Z776,Z3291,Z776,Z776⟩,⟨Z1429,Z3868,Z1429,Z1429⟩,Z2066⟩,⟨⟨Z272,Z2801,Z272,Z272⟩,⟨(R Z983 u81 81),Z3432,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1572,Z2228⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z2999,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u118 Z1125 118),Z3574,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1775,Z2339⟩⟩,⟨⟨⟨Z61,(R u80 Z2476 80),Z61,Z61⟩,⟨Z664,(R Z3157 u121 121),Z664,Z664⟩,⟨(R u25 Z1298 25),Z3764,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1957⟩,⟨⟨Z184,(R u49 Z2693 49),Z184,Z184⟩,⟨(R u80 Z825 80),Z3311,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u25 Z1464 25),Z3885,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z296,Z2822,Z296,Z296⟩,⟨Z1013,Z3458,Z1013,Z1013⟩,Z1597,Z2244⟩,⟨⟨Z474,Z3033,Z474,Z474⟩,⟨Z1166,Z3613,Z1166,Z1166⟩,Z1809,Z2365⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2531 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z691,(R u118 Z3201 118),Z691,Z691⟩,⟨(R u25 Z1344 25),Z3803,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z1993⟩,⟨⟨(R u1 Z211 1),(R u118 Z2762 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z921,Z3333,Z921,Z921⟩,⟨Z1508,Z3916,Z1508,Z1508⟩,(R u105 Z2144 105)⟩,⟨⟨Z318,(R (R (R Z2863 u24 24) u40 40) u54 54),Z318,Z318⟩,⟨Z1044,Z3509,Z1044,Z1044⟩,(R u96 (R u80 Z1652 80) 96),Z2271⟩,⟨⟨Z519,Z3061,Z519,Z519⟩,⟨Z1186,Z3660,Z1186,Z1186⟩,Z1849,Z2384⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2588 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z742,(R Z3235 u64 64),Z742,Z742⟩,⟨(R u89 Z1382 89),Z3847,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2021⟩,⟨⟨Z250,(R u118 Z2781 118),Z250,Z250⟩,⟨Z946,Z3370,Z946,Z946⟩,(R u96 Z1538 96),(R u41 Z2183 41)⟩,⟨⟨Z343,Z2963,Z343,Z343⟩,⟨Z1084,Z3536,Z1084,Z1084⟩,Z1749,(R u105 Z2303 105)⟩,⟨⟨Z565,Z3094,Z565,Z565⟩,⟨(R u96 Z1232 96),Z3699,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z1880,Z2403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2435,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z615,Z3133,Z615,Z615⟩,⟨(R u89 Z1277 89),Z3739,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1929⟩,⟨⟨Z172,Z2641,Z172,Z172⟩,⟨(R u96 (R u80 Z809 80) 96),Z3296,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1435,Z3872,Z1435,Z1435⟩,Z2070⟩,⟨⟨Z282,Z2805,Z282,Z282⟩,⟨Z991,Z3437,Z991,Z991⟩,(R u96 Z1582 96),Z2232⟩,⟨⟨(R u80 Z388 80),Z3009,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u118 Z1130 118),Z3579,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1785,Z2343⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2491 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z669 u73 73),(R (R Z3179 u54 54) u64 64),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u89 Z1317 89),Z3771,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1961⟩,⟨⟨Z188,(R u49 Z2700 49),Z188,Z188⟩,⟨Z896,Z3320,Z896,Z896⟩,⟨(R u89 Z1474 89),Z3897,(R u89 Z1474 89),(R u89 Z1474 89)⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z302,Z2829,Z302,Z302⟩,⟨Z1017,Z3464,Z1017,Z1017⟩,(R u96 (R u80 Z1635 80) 96),Z2257⟩,⟨⟨(R Z483 u9 9),Z3043,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1170 u24 24),Z3637,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1817 u97 97),Z2370⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u118 (R u113 Z2554 113) 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z695 u16 16),Z3211,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u25 Z1354 25),Z3823,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z2000 u40 40)⟩,⟨⟨(R u65 Z221 65),(R u118 Z2769 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z925,Z3337,Z925,Z925⟩,Z1518,(R u105 Z2148 105)⟩,⟨⟨Z328,(R u118 Z2868 118),Z328,Z328⟩,⟨Z1056,Z3515,Z1056,Z1056⟩,Z1724,Z2276⟩,⟨⟨Z529,Z3068,Z529,Z529⟩,⟨Z1191,Z3668,Z1191,Z1191⟩,Z1862,Z2388⟩⟩,⟨⟨⟨Z146,Z2600,Z146,Z146⟩,⟨(R Z747 u16 16),Z3249,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1402,Z3854,Z1402,Z1402⟩,Z2026⟩,⟨⟨Z257,(R u118 Z2785 118),Z257,Z257⟩,⟨(R Z957 u17 17),Z3385,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u96 Z1542 96),(R u105 Z2197 105)⟩,⟨⟨Z347,(R Z2970 u57 57),Z347,Z347⟩,⟨(R Z1093 u81 81),Z3542,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1754,(R u105 Z2313 105)⟩,⟨⟨Z573,(R Z3102 u116 116),Z573,Z573⟩,⟨(R u96 Z1236 96),Z3706,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z1887,Z2413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z2458 u16 16) u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z622,Z3140,Z622,Z622⟩,⟨(R u25 Z1290 25),Z3755,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1946 u40 40)⟩,⟨⟨Z176,Z2645,Z176,Z176⟩,⟨(R u80 Z814 80),Z3301,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1440,Z3876,Z1440,Z1440⟩,Z2076⟩,⟨⟨Z287,Z2813,Z287,Z287⟩,⟨Z999,Z3446,Z999,Z999⟩,(R u96 Z1586 96),Z2236⟩,⟨⟨(R u80 Z397 80),Z3019,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u118 Z1139 118),Z3591,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z1791 u33 33),Z2347⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2507 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z677,(R Z3183 u54 54),Z677,Z677⟩,⟨(R u89 Z1321 89),Z3778,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R u118 Z1967 118)⟩,⟨⟨Z194,(R u118 (R u113 Z2713 113) 118),Z194,Z194⟩,⟨Z900,Z3324,Z900,Z900⟩,⟨(R u89 Z1484 89),Z3903,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u41 Z2121 41)⟩,⟨⟨Z306,Z2833,Z306,Z306⟩,⟨Z1023,Z3491,Z1023,Z1023⟩,(R u96 (R u80 Z1640 80) 96),Z2261⟩,⟨⟨(R Z506 u73 73),(R Z3047 u121 121),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1174,Z3645,Z1174,Z1174⟩,Z1832,Z2374⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2558 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z724,Z3227,Z724,Z724⟩,⟨Z1366,Z3828,Z1366,Z1366⟩,Z2011⟩,⟨⟨(R u65 Z231 65),(R u118 Z2773 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z933 u81 81),Z3343,(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1522 u32 32),(R u105 Z2152 105)⟩,⟨⟨Z332,(R u118 Z2881 118),Z332,Z332⟩,⟨(R Z1068 u17 17),Z3524,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1729,(R u41 Z2283 41)⟩,⟨⟨(R Z538 u9 9),(R Z3075 u64 64),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1196,Z3675,Z1196,Z1196⟩,(R Z1868 u116 116),Z2392⟩⟩,⟨⟨⟨Z150,(R u113 Z2615 113),Z150,Z150⟩,⟨(R u80 Z752 80),Z3255,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1409,Z3859,Z1409,Z1409⟩,Z2057⟩,⟨⟨Z261,Z2790,Z261,Z261⟩,⟨Z967,Z3395,Z967,Z967⟩,Z1546,(R u105 Z2207 105)⟩,⟨⟨Z352,Z2985,Z352,Z352⟩,⟨Z1101,Z3557,Z1101,Z1101⟩,(R Z1759 u97 97),(R u105 Z2320 105)⟩,⟨⟨Z580,Z3107,Z580,Z580⟩,⟨(R u96 Z1241 96),Z3713,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z1896 u33 33),Z2418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u80 Z2465 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z653,Z3147,Z653,Z653⟩,⟨(R u25 Z1294 25),Z3760,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R (R Z1950 u40 40) u54 54)⟩,⟨⟨Z180,Z2651,Z180,Z180⟩,⟨(R u96 (R u80 Z819 80) 96),(R u96 Z3306 96),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u25 Z1454 25),Z3880,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2082⟩,⟨⟨Z292,Z2818,Z292,Z292⟩,⟨Z1009,Z3452,Z1009,Z1009⟩,Z1593,Z2240⟩,⟨⟨Z470,(R Z3025 u57 57),Z470,Z470⟩,⟨Z1160,Z3601,Z1160,Z1160⟩,Z1799,Z2357⟩⟩,⟨⟨⟨Z88,(R u49 Z2524 49),Z88,Z88⟩,⟨Z681,Z3191,Z681,Z681⟩,⟨Z1340,Z3789,Z1340,Z1340⟩,Z1977⟩,⟨⟨(R u1 Z201 1),(R u113 Z2720 113),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z906 u17 17),Z3328,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u89 Z1491 89),Z3910,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u41 Z2125 41)⟩,⟨⟨Z310,Z2839,Z310,Z310⟩,⟨(R Z1039 u116 116),Z3500,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u96 (R u80 Z1646 80) 96),Z2266⟩,⟨⟨(R Z510 u73 73),Z3054,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1181,Z3652,Z1181,Z1181⟩,(R Z1843 u40 40),Z2379⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2578 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z738,Z3231,Z738,Z738⟩,⟨(R u89 Z1371 89),Z3832,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2016⟩,⟨⟨(R u65 Z239 65),(R u118 Z2777 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z942,Z3351,Z942,Z942⟩,(R u96 Z1530 96),(R u41 Z2172 41)⟩,⟨⟨Z336,Z2957,Z336,Z336⟩,⟨Z1076,Z3530,Z1076,Z1076⟩,(R Z1734 u33 33),(R u41 Z2293 41)⟩,⟨⟨(R Z560 u73 73),Z3079,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1200,Z3682,Z1200,Z1200⟩,Z1873,Z2399⟩⟩,⟨⟨⟨Z154,Z2633,Z154,Z154⟩,⟨(R u80 Z758 80),Z3260,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u96 Z1425 96),Z3863,(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2061⟩,⟨⟨Z265,Z2794,Z265,Z265⟩,⟨Z971,Z3417,Z971,Z971⟩,Z1568,(R u105 Z2211 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z2990,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1118 u24 24) u54 54),Z3564,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1770,Z2332⟩,⟨⟨(R Z588 u16 16),Z3115,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 Z1247 96),Z3721,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z1901,Z2425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2431,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u80 Z602 80),(R Z3127 u57 57),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3733,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1922 u97 97)⟩,⟨⟨Z160,Z2638,Z160,Z160⟩,⟨(R u80 Z804 80),Z3293,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u96 Z1431 96),Z3869,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2067⟩,⟨⟨Z276,Z2802,Z276,Z276⟩,⟨(R Z986 u81 81),Z3433,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1573,Z2229⟩,⟨⟨(R u80 Z381 80),Z3004,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1126,Z3575,Z1126,Z1126⟩,Z1782,Z2340⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u80 Z2479 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z665 u73 73),Z3158,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1314,Z3765,Z1314,Z1314⟩,(R u118 Z1958 118)⟩,⟨⟨Z185,(R u49 Z2694 49),Z185,Z185⟩,⟨Z883,Z3317,Z883,Z883⟩,⟨(R u25 Z1465 25),Z3886,(R u25 Z1465 25),(R u25 Z1465 25)⟩,(R u105 Z2101 105)⟩,⟨⟨Z297,Z2823,Z297,Z297⟩,⟨(R Z1014 u24 24),Z3460,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1598,Z2247⟩,⟨⟨Z475,Z3034,Z475,Z475⟩,⟨Z1167,Z3620,Z1167,Z1167⟩,Z1810,Z2366⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2532 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z692 u16 16),(R u118 Z3202 118),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u25 Z1345 25),Z3806,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1994⟩,⟨⟨(R u1 Z212 1),(R u118 Z2763 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z922,Z3334,Z922,Z922⟩,Z1509,(R u105 Z2145 105)⟩,⟨⟨Z320,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z320,Z320⟩,⟨Z1045,Z3510,Z1045,Z1045⟩,(R u96 Z1654 96),Z2272⟩,⟨⟨Z520,Z3062,Z520,Z520⟩,⟨Z1187,Z3661,Z1187,Z1187⟩,Z1851,Z2385⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2589 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z743,(R Z3236 u64 64),Z743,Z743⟩,⟨(R u89 Z1383 89),Z3848,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2022⟩,⟨⟨Z251,(R u118 Z2782 118),Z251,Z251⟩,⟨Z953,Z3372,Z953,Z953⟩,(R u96 Z1539 96),(R u41 Z2185 41)⟩,⟨⟨Z344,Z2964,Z344,Z344⟩,⟨(R Z1089 u81 81),Z3538,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1750,(R u105 Z2307 105)⟩,⟨⟨Z567,(R Z3099 u116 116),Z567,Z567⟩,⟨Z1233,Z3701,Z1233,Z1233⟩,Z1881,Z2408⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2436,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z618,Z3134,Z618,Z618⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3745,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1931⟩,⟨⟨Z173,Z2642,Z173,Z173⟩,⟨(R u80 Z810 80),(R u96 Z3297 96),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u96 Z1437 96),Z3873,(R u96 Z1437 96),(R u96 Z1437 96)⟩,Z2072⟩,⟨⟨Z283,Z2806,Z283,Z283⟩,⟨Z992,Z3439,Z992,Z992⟩,(R u96 Z1583 96),Z2233⟩,⟨⟨(R u80 Z390 80),Z3016,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u118 Z1131 118),Z3581,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R Z1786 u33 33),Z2344⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2495 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z670 u73 73),(R (R Z3180 u54 54) u64 64),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1318 89),Z3773,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u118 Z1962 118)⟩,⟨⟨Z189,(R Z2705 u54 54),Z189,Z189⟩,⟨Z897,Z3321,Z897,Z897⟩,⟨(R u89 Z1478 89),Z3898,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2117⟩,⟨⟨Z303,Z2830,Z303,Z303⟩,⟨Z1018,Z3465,Z1018,Z1018⟩,(R u96 Z1637 96),Z2258⟩,⟨⟨(R Z484 u9 9),Z3044,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1171 u24 24),Z3639,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1818,Z2371⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u118 (R u113 Z2555 113) 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z697 u16 16),Z3222,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u25 Z1355 25),Z3825,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R Z2001 u40 40)⟩,⟨⟨(R u65 Z225 65),(R u118 Z2770 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z927,Z3339,Z927,Z927⟩,Z1519,(R u105 Z2149 105)⟩,⟨⟨Z329,(R u118 Z2869 118),Z329,Z329⟩,⟨Z1057,Z3517,Z1057,Z1057⟩,Z1725,(R u41 Z2277 41)⟩,⟨⟨Z530,Z3072,Z530,Z530⟩,⟨Z1192,Z3670,Z1192,Z1192⟩,(R Z1865 u116 116),Z2389⟩⟩,⟨⟨⟨Z147,(R u113 Z2612 113),Z147,Z147⟩,⟨(R Z748 u16 16),Z3250,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1403,Z3855,Z1403,Z1403⟩,Z2027⟩,⟨⟨Z258,(R u118 Z2786 118),Z258,Z258⟩,⟨(R Z958 u17 17),Z3392,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1543,(R u105 Z2198 105)⟩,⟨⟨Z348,(R Z2971 u57 57),Z348,Z348⟩,⟨(R Z1094 u81 81),Z3543,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1755,(R u105 Z2314 105)⟩,⟨⟨Z574,(R Z3103 u116 116),Z574,Z574⟩,⟨(R u96 Z1238 96),Z3708,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z1892 u33 33),Z2414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z2459 u16 16) u40 40) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z634,Z3141,Z634,Z634⟩,⟨(R u25 Z1291 25),Z3756,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R (R Z1947 u40 40) u54 54)⟩,⟨⟨Z177,Z2646,Z177,Z177⟩,⟨(R u96 (R u80 Z815 80) 96),Z3302,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,⟨Z1447,Z3877,Z1447,Z1447⟩,Z2078⟩,⟨⟨Z289,Z2815,Z289,Z289⟩,⟨Z1003,Z3447,Z1003,Z1003⟩,(R u96 Z1587 96),Z2237⟩,⟨⟨(R u80 Z399 80),(R Z3020 u57 57),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u118 Z1140 118),Z3594,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1796,Z2348⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2511 113),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z678,(R (R Z3184 u54 54) u64 64),Z678,Z678⟩,⟨(R u89 Z1322 89),Z3782,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1968⟩,⟨⟨(R u1 Z195 1),(R u118 (R u113 Z2714 113) 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z901,Z3325,Z901,Z901⟩,⟨(R u89 Z1485 89),Z3907,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R u41 Z2122 41)⟩,⟨⟨Z307,Z2834,Z307,Z307⟩,⟨Z1036,Z3493,Z1036,Z1036⟩,(R u96 (R u80 Z1642 80) 96),Z2263⟩,⟨⟨(R Z507 u73 73),(R Z3049 u121 121),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1177,Z3647,Z1177,Z1177⟩,(R Z1839 u40 40),Z2375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z735,Z3228,Z735,Z735⟩,⟨(R u89 Z1368 89),Z3829,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2012⟩,⟨⟨(R u65 Z232 65),(R u118 Z2774 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z934 u81 81),Z3345,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1523 u32 32),(R u105 Z2153 105)⟩,⟨⟨Z333,(R u118 Z2882 118),Z333,Z333⟩,⟨Z1070,Z3525,Z1070,Z1070⟩,Z1730,(R u41 Z2287 41)⟩,⟨⟨Z544,Z3076,Z544,Z544⟩,⟨Z1197,Z3677,Z1197,Z1197⟩,(R Z1869 u116 116),Z2396⟩⟩,⟨⟨⟨Z151,(R u113 Z2616 113),Z151,Z151⟩,⟨(R u80 Z754 80),Z3256,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1410,Z3860,Z1410,Z1410⟩,Z2058⟩,⟨⟨Z262,Z2791,Z262,Z262⟩,⟨Z968,Z3397,Z968,Z968⟩,Z1551,(R u105 Z2208 105)⟩,⟨⟨Z353,Z2986,Z353,Z353⟩,⟨Z1103,Z3559,Z1103,Z1103⟩,(R Z1762 u97 97),Z2326⟩,⟨⟨Z581,Z3108,Z581,Z581⟩,⟨(R u96 Z1242 96),Z3716,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z1897 u33 33),Z2422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u80 Z2468 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z654,(R Z3152 u121 121),Z654,Z654⟩,⟨(R u25 Z1295 25),Z3761,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R u118 Z1953 118)⟩,⟨⟨Z181,Z2652,Z181,Z181⟩,⟨(R u96 (R u80 Z820 80) 96),(R u96 Z3308 96),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨(R u25 Z1458 25),Z3881,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R u41 Z2085 41)⟩,⟨⟨Z293,Z2819,Z293,Z293⟩,⟨(R Z1010 u24 24),Z3454,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1594,Z2241⟩,⟨⟨Z471,Z3030,Z471,Z471⟩,⟨Z1161,Z3608,Z1161,Z1161⟩,Z1800,Z2358⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2525 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z688,(R u118 Z3192 118),Z688,Z688⟩,⟨Z1341,Z3792,Z1341,Z1341⟩,Z1989⟩,⟨⟨(R u1 Z205 1),(R u113 Z2724 113),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z907 u17 17),Z3330,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u89 Z1492 89),Z3911,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u41 Z2126 41)⟩,⟨⟨Z314,Z2840,Z314,Z314⟩,⟨(R Z1040 u116 116),Z3505,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u96 (R u80 Z1648 80) 96),Z2267⟩,⟨⟨Z512,Z3055,Z512,Z512⟩,⟨Z1182,Z3653,Z1182,Z1182⟩,(R Z1844 u40 40),Z2380⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2579 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z739,(R Z3232 u64 64),Z739,Z739⟩,⟨(R u89 Z1378 89),Z3842,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2018⟩,⟨⟨Z244,(R u118 Z2778 118),Z244,Z244⟩,⟨Z943,Z3361,Z943,Z943⟩,Z1534,(R u41 Z2173 41)⟩,⟨⟨Z340,Z2958,Z340,Z340⟩,⟨Z1077,Z3531,Z1077,Z1077⟩,(R Z1735 u33 33),(R u41 Z2294 41)⟩,⟨⟨(R Z561 u73 73),Z3081,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1228,Z3684,Z1228,Z1228⟩,Z1874,Z2400⟩⟩,⟨⟨⟨Z155,Z2634,Z155,Z155⟩,⟨(R u80 Z759 80),Z3261,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u96 Z1426 96),Z3864,(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2062⟩,⟨⟨Z266,Z2795,Z266,Z266⟩,⟨Z972,Z3418,Z972,Z972⟩,Z1569,(R u105 Z2212 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z2991,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1119 u24 24) u54 54),Z3566,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1771,Z2333⟩,⟨⟨Z589,Z3119,Z589,Z589⟩,⟨Z1250,Z3722,Z1250,Z1250⟩,Z1911,Z2426⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
