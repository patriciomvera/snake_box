import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7584161893) (lf 57349) (lf 57349)) (node (lf 1677893641) (lf 3490065) (lf 1677893641) (lf 1677893641)) (lf 132503030833297) (lf 100344827939107644646129676)) (node (node (lf 40134926016521) (lf 110620845065368920025317422) (lf 40134926016521) (lf 40134926016521)) (node (lf 10671562897) (lf 3457327) (lf 10671562897) (lf 10671562897)) (lf 35737953542169) (lf 123709085556881)) (node (node (lf 86321394720907) (lf 139654554501302) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005875314855) (lf 3342681) (lf 127005875314855) (lf 127005875314855)) (lf 34638576082975) (lf 12691792315561036808216)) (node (node (lf 149534722342924) (lf 141304358985951) (lf 149534722342924) (lf 149534722342924)) (node (lf 59926403964941) (lf 3219847) (lf 59926403964941) (lf 59926403964941)) (lf 56630151028807) (lf 140202833862815))) (node (node (node (lf 2483200005) (lf 7449960523) (lf 2483200005) (lf 2483200005)) (node (lf 10404368998033204142090) (lf 3490073) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1482805) (lf 990904631520952460)) (node (node (lf 110512261243017) (lf 131407143362735) (lf 110512261243017) (lf 110512261243017)) (node (lf 1008893188419813520) (lf 3506487) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 864792845495992472) (lf 1744981)) (node (node (lf 6346382602072256233604) (lf 69827377979483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57727112224777) (lf 3195235) (lf 57727112224777) (lf 57727112224777)) (lf 140200686117023) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 141304358904033) (lf 29139004497941) (lf 29139004497941)) (node (lf 792728653582860428) (lf 3473791) (lf 792728653582860428) (lf 792728653582860428)) (lf 127008023109831) (lf 17248821457))) (node (node (node (lf 1543577607) (lf 68726792478797) (lf 1543577607) (lf 1543577607)) (node (lf 51131384569869) (lf 3473695) (lf 51131384569869) (lf 51131384569869)) (lf 16443154581) (lf 114912858300615)) (node (node (lf 5033517067) (lf 141303419117745) (lf 5033517067) (lf 5033517067)) (node (lf 10773348923201055662084) (lf 3522881) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 16845889723) (lf 1761367)) (node (node (lf 43432789794827) (lf 68727732084797) (lf 43432789794827) (lf 43432789794827)) (node (lf 828759099802173604) (lf 3244397) (lf 828759099802173604) (lf 828759099802173604)) (lf 175926223011896) (lf 123709890928797)) (node (node (lf 117110136316053) (lf 3227907) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524510375) (lf 2064508) (lf 97318524510375) (lf 97318524510375)) (lf 936859236700815496) (lf 7315693605))) (node (node (node (lf 13355835527) (lf 69826572574827) (lf 13355835527) (lf 13355835527)) (node (lf 52231030431771) (lf 3457321) (lf 52231030431771) (lf 52231030431771)) (lf 12416639127) (lf 8781650092566125265038)) (node (node (lf 42332338626571) (lf 139104664461493) (lf 42332338626571) (lf 42332338626571)) (node (lf 30239724216359) (lf 3391821) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311901) (lf 1108007568553853078)) (node (node (lf 113811198697611) (lf 1153060609606975708) (lf 113811198697611) (lf 113811198697611)) (node (lf 10994736881380318601226) (lf 3342709) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 11953940565911115702276) (lf 53332689936415)) (node (node (lf 10256777044239291965446) (lf 3383707) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8781505959783715651726) (lf 113813212455051) (lf 7986798663)))) (node (node (node (node (lf 1106053) (lf 7047258153) (lf 1106053) (lf 1106053)) (node (lf 10268876937) (lf 3277077) (lf 10268876937) (lf 10268876937)) (lf 7084346957107568115856) (lf 114912724082829)) (node (node (lf 110510650499207) (lf 132507192090799) (lf 110510650499207) (lf 110510650499207)) (node (lf 15101075615) (lf 3195187) (lf 15101075615) (lf 15101075615)) (lf 35737953443865) (lf 132505178546321)) (node (node (lf 112710479093899) (lf 974965) (lf 112710479093899) (lf 112710479093899)) (node (lf 819750800968704134) (lf 3244381) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672815) (lf 6241869851)) (node (node (lf 9731956877) (lf 140204578824415) (lf 9731956877) (lf 9731956877)) (node (lf 11068316684945203691532) (lf 3342715) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 56630151012359) (lf 140202699514015))) (node (node (node (lf 9463472261) (lf 7181262891) (lf 9463472261) (lf 9463472261)) (node (lf 102814874558603) (lf 3277083) (lf 102814874558603) (lf 102814874558603)) (lf 4094074917) (lf 61029271330891)) (node (node (lf 7379454317793767399558) (lf 9372022478413690945710) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1008911880117485712) (lf 3178813) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 4228358203) (lf 696341)) (node (node (lf 7527046286980976582788) (lf 13946306041455445753914) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10920940896786378440712) (lf 3342691) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 105015642808479) (lf 68725987057749)) (node (node (lf 29139004465157) (lf 141304224686273) (lf 29139004465157) (lf 29139004465157)) (node (lf 1433647) (lf 1245208) (lf 1433647) (lf 1433647)) (lf 1035945575462789254) (lf 876647))) (node (node (node (lf 2617368583) (lf 62129722662989) (lf 2617368583) (lf 2617368583)) (node (lf 10478164998020038606860) (lf 3227941) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 3825655847) (lf 113813078204559)) (node (node (lf 11476770955) (lf 1153054011731607728) (lf 11476770955) (lf 11476770955)) (node (lf 95119098552453) (lf 3293509) (lf 95119098552453) (lf 95119098552453)) (lf 1126004372998013082) (lf 712727)) (node (node (lf 43433863667727) (lf 68727329366077) (lf 43433863667727) (lf 43433863667727)) (node (lf 828759099802157192) (lf 3285391) (lf 828759099802157192) (lf 828759099802157192)) (lf 17248559289) (lf 139103053717709)) (node (node (lf 954848893111279748) (lf 3293443) (lf 954848893111279748) (lf 954848893111279748)) (lf 97318524477583) (lf 1663051) (lf 107598678076773038304034852))) (node (node (node (lf 7305658333200028598407) (lf 62129856897103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551816850382935736334) (lf 3260715) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12282290327) (lf 132505178595533)) (node (node (lf 15944059559941) (lf 138554908508340) (lf 15944059559941) (lf 15944059559941)) (node (lf 56628540153895) (lf 3359055) (lf 56628540153895) (lf 56628540153895)) (lf 68723570745373) (lf 712777)) (node (node (lf 113811198828687) (lf 2089087) (lf 113811198828687) (lf 113811198828687)) (node (lf 102815948431499) (lf 3277175) (lf 102815948431499) (lf 102815948431499)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 118207768879239) (lf 3326217) (lf 118207768879239) (lf 118207768879239)) (lf 106114751783085) (lf 128656552321162) (lf 16577847527)))) (node (node (node (node (lf 1089541) (lf 62129453998121) (lf 1089541) (lf 1089541)) (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (lf 450613) (lf 121510062301381)) (node (node (lf 92918464454789) (lf 140203907735759) (lf 92918464454789) (lf 92918464454789)) (node (lf 12953297041) (lf 3326259) (lf 12953297041) (lf 12953297041)) (lf 106115288719529) (lf 8855446076609906933904)) (node (node (lf 112709673787525) (lf 974905) (lf 112709673787525) (lf 112709673787525)) (node (lf 1035927981531652230) (lf 3375457) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 96114251522628260181950494) (lf 8255135819)) (node (node (lf 9731940489) (lf 9445881521099734106302) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238057828838834188) (lf 3441021) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12027736550504451858438) (lf 6510338141))) (node (node (node (lf 11074117765) (lf 16040943787) (lf 11074117765) (lf 11074117765)) (node (lf 102265185853578) (lf 3391773) (lf 102265185853578) (lf 102265185853578)) (lf 7852171301) (lf 61028197523471)) (node (node (lf 1812045835) (lf 1657386792662171752) (lf 1812045835) (lf 1812045835)) (node (lf 55528357437477) (lf 3277119) (lf 55528357437477) (lf 55528357437477)) (lf 4228341803) (lf 5704818709)) (node (node (lf 43431850270731) (lf 140204713140411) (lf 43431850270731) (lf 43431850270731)) (node (lf 92919941079177) (lf 3506533) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 68725987057693)) (node (node (lf 10182836931263069331460) (lf 1157564759124345024) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 61027123585063) (lf 1409068) (lf 61027123585063) (lf 61027123585063)) (lf 4899512329) (lf 1925351))) (node (node (node (lf 4765048839) (lf 62129722466349) (lf 4765048839) (lf 4765048839)) (node (lf 14832345229) (lf 3162407) (lf 14832345229) (lf 14832345229)) (lf 4228309015) (lf 131406606491847)) (node (node (lf 13624270987) (lf 8389566565) (lf 13624270987) (lf 13624270987)) (node (lf 125905424130181) (lf 3293511) (lf 125905424130181) (lf 125905424130181)) (lf 33539064438813) (lf 7986667591)) (node (node (lf 113809185431691) (lf 14020088513050675347516) (lf 113809185431691) (lf 113809185431691)) (node (lf 58827026571307) (lf 3441009) (lf 58827026571307) (lf 58827026571307)) (lf 46734412161093) (lf 1826911)) (node (node (lf 1237015) (lf 3391749) (lf 1237015) (lf 1237015)) (lf 131404458746027) (lf 50032947060747) (lf 134155788124324))) (node (node (node (lf 40133315338247) (lf 62129856700463) (lf 40133315338247) (lf 40133315338247)) (node (lf 10551960982613777367054) (lf 3391789) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1515577) (lf 114912858284177)) (node (node (lf 42333143965709) (lf 8523800663) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628003266567) (lf 3539279) (lf 56628003266567) (lf 56628003266567)) (lf 35738356244511) (lf 6510256153)) (node (node (lf 7600842271574581174410) (lf 69826438225983) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 129204361715851) (lf 3408249) (lf 129204361715851) (lf 129204361715851)) (lf 117111747289221) (lf 69825364353055)) (node (node (lf 819742003801809030) (lf 3260685) (lf 819742003801809030) (lf 819742003801809030)) (lf 97318524493969) (lf 51132458688525) (lf 16577781927)))) (node (node (node (node (lf 4630585349) (lf 8255283307) (lf 4630585349) (lf 4630585349)) (node (lf 50031738724379) (lf 3375385) (lf 50031738724379) (lf 50031738724379)) (lf 1499317) (lf 990906280989769924)) (node (node (lf 110512261111941) (lf 140203773485231) (lf 110512261111941) (lf 110512261111941)) (node (lf 15100747921) (lf 3522869) (lf 15100747921) (lf 15100747921)) (lf 106115288703129) (lf 745559)) (node (node (lf 95118293049477) (lf 860217) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241189) (lf 3490145) (lf 57727112241189) (lf 57727112241189)) (lf 106115691372703) (lf 1810525)) (node (node (lf 11879456905) (lf 9408965512754617893054) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 3359103) (lf 95119232770189) (lf 95119232770189)) (lf 113812943986823) (lf 15101321425))) (node (node (node (lf 13221798021) (lf 1126030764498567338) (lf 13221798021) (lf 13221798021)) (node (lf 51129237069837) (lf 3522845) (lf 51129237069837) (lf 51129237069837)) (lf 12416622741) (lf 12322920480632667160590)) (node (node (lf 2885804043) (lf 202317723697256) (lf 2885804043) (lf 2885804043)) (node (lf 55528894341157) (lf 3408193) (lf 55528894341157) (lf 55528894341157)) (lf 8254873627) (lf 16443416773)) (node (node (lf 25840603766799) (lf 138555311341754) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716705222821) (lf 3391851) (lf 101716705222821) (lf 101716705222821)) (lf 1441187619047702584) (lf 68725718491165)) (node (node (lf 86321931657349) (lf 3162371) (lf 86321931657349) (lf 86321931657349)) (node (lf 11142328842320922066958) (lf 1671244) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 114912455614601) (lf 7047258181))) (node (node (node (lf 11208302727) (lf 68726792233005) (lf 11208302727) (lf 11208302727)) (node (lf 34636696870935) (lf 3309863) (lf 34636696870935) (lf 34636696870935)) (lf 7986405399) (lf 8781650092566125297862)) (node (node (lf 7453250302387237781643) (lf 7852433461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026915284316102788) (lf 3244363) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738221977629) (lf 16577716439)) (node (node (lf 96217938927759) (lf 141304224768245) (lf 96217938927759) (lf 96217938927759)) (node (lf 10994520702001000833034) (lf 3539313) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 55530505150469) (lf 53332690001999)) (node (node (lf 30238650327047) (lf 3482023) (lf 30238650327047) (lf 30238650327047)) (lf 131403384938639) (lf 12175328513094859710474) (lf 7047274535))) (node (node (node (lf 40133315338245) (lf 69826438291535) (lf 40133315338245) (lf 40133315338245)) (node (lf 10671595673) (lf 3522861) (lf 10671595673) (lf 10671595673)) (lf 31339772715033) (lf 123709085556937)) (node (node (lf 42334217674757) (lf 140204310323415) (lf 42334217674757) (lf 42334217674757)) (node (lf 100617059377319) (lf 3277139) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956087) (lf 794697)) (node (node (lf 9346855575561) (lf 14093884496544365527102) (lf 9346855575561) (lf 9346855575561)) (node (lf 24741897609229) (lf 3539321) (lf 24741897609229) (lf 24741897609229)) (lf 1026937276696404100) (lf 140202833862871)) (node (node (lf 1253401) (lf 3375377) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 12249124504285601153092) (lf 62129454243913))))) (node (node (node (node (node (lf 90117) (lf 62129454227529) (lf 90117) (lf 90117)) (node (lf 3825410069) (lf 3522833) (lf 3825410069) (lf 3825410069)) (lf 132504104607913) (lf 12249124504285601103884)) (node (node (lf 40134926082057) (lf 110621361574202983892762670) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953313433) (lf 3506479) (lf 12953313433) (lf 12953313433)) (lf 4362543157) (lf 132505178579089)) (node (node (lf 95117487743115) (lf 139654554370230) (lf 95117487743115) (lf 95117487743115)) (node (lf 127004935774343) (lf 3359067) (lf 127004935774343) (lf 127004935774343)) (lf 69823216705583) (lf 6376104027)) (node (node (lf 149534722342920) (lf 141304358985919) (lf 149534722342920) (lf 149534722342920)) (node (lf 59927477723173) (lf 3244411) (lf 59927477723173) (lf 59927477723173)) (lf 43435608825863) (lf 140202699579599))) (node (node (node (lf 4630683653) (lf 7449960491) (lf 4630683653) (lf 4630683653)) (node (lf 10404369013426366930954) (lf 3522841) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4094107701) (lf 990906280989720716)) (node (node (lf 6198790635083801870468) (lf 140203773255855) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1008911880251736216) (lf 3391803) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 864792845495894168) (lf 761941)) (node (node (lf 7526974222789667537028) (lf 69827377979451) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920724715757726105608) (lf 3228003) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 105015911243935) (lf 51133398229021)) (node (node (lf 46731190542357) (lf 141304358904001) (lf 46731190542357) (lf 46731190542357)) (node (lf 96768634470540) (lf 3506559) (lf 96768634470540) (lf 96768634470540)) (lf 118211393151111) (lf 1153045214564942032))) (node (node (node (lf 2617319431) (lf 68726792478765) (lf 2617319431) (lf 2617319431)) (node (lf 10478020865789331144716) (lf 3490079) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1098979476296204436) (lf 131405666967751)) (node (node (lf 80396297311661228071944203) (lf 140753663541456) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10773348927599102173188) (lf 3547567) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12550758555) (lf 778327)) (node (node (lf 25840603750407) (lf 68727732019261) (lf 25840603750407) (lf 25840603750407)) (node (lf 792726454291169416) (lf 3260781) (lf 792726454291169416) (lf 792726454291169416)) (lf 12953575609) (lf 139103322218701)) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015240155307) (lf 2080894) (lf 105015240155307) (lf 105015240155307)) (lf 110514207752328) (lf 7852564549))) (node (node (node (lf 11208417415) (lf 62129856929871) (lf 11208417415) (lf 11208417415)) (node (lf 34636696838159) (lf 3506473) (lf 34636696838159) (lf 34636696838159)) (lf 16577405111) (lf 8781650092016033906830)) (node (node (lf 24740957888523) (lf 139104664330421) (lf 24740957888523) (lf 24740957888523)) (node (lf 25841275035655) (lf 3457357) (lf 25841275035655) (lf 25841275035655)) (lf 33538661785629) (lf 6510272585)) (node (node (lf 96217938911367) (lf 140754468946140) (lf 96217938911367) (lf 96217938911367)) (node (lf 102816082665643) (lf 3211639) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 100615985504407) (lf 3424519) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715618958) (lf 129206375243915) (lf 7986798631)))) (node (node (node (node (lf 1138821) (lf 57731139051561) (lf 1138821) (lf 1138821)) (node (lf 12416393365) (lf 3293461) (lf 12416393365) (lf 12416393365)) (lf 8855301943827497320592) (lf 121509793849541)) (node (node (lf 92919001325703) (lf 140203907735783) (lf 92919001325703) (lf 92919001325703)) (node (lf 10537345169) (lf 3227955) (lf 10537345169) (lf 10537345169)) (lf 4362543145) (lf 132506252353681)) (node (node (lf 112711552835723) (lf 7986913337) (lf 112711552835723) (lf 112711552835723)) (node (lf 1035927981531660455) (lf 3244383) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823216672799) (lf 6376087627)) (node (node (lf 97316511015053) (lf 140204578824383) (lf 97316511015053) (lf 97316511015053)) (node (lf 11068532865973856059428) (lf 3375485) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12027736550504854519879) (lf 1008928926440472734))) (node (node (node (lf 10000343173) (lf 109412288176133265261412394) (lf 10000343173) (lf 10000343173)) (node (lf 102815008776331) (lf 3293467) (lf 102815008776331) (lf 102815008776331)) (lf 4094074901) (lf 52232104534031)) (node (node (lf 7379454317793767399556) (lf 1974385) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351717) (lf 3244349) (lf 1351717) (lf 1351717)) (lf 4094124075) (lf 6241820741)) (node (node (lf 1171471) (lf 13946297033705294348346) (lf 1171471) (lf 1171471)) (node (lf 10920940896786378424328) (lf 3391845) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 140200551833775) (lf 53332555767837)) (node (node (lf 46731190509573) (lf 141304224555201) (lf 46731190509573) (lf 46731190509573)) (node (lf 25841409253391) (lf 1277980) (lf 25841409253391) (lf 25841409253391)) (lf 1035945575865442438) (lf 194620672491620))) (node (node (node (lf 4764852231) (lf 62129722662957) (lf 4764852231) (lf 4764852231)) (node (lf 10478164998020038557708) (lf 3260709) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 3825655831) (lf 131406606491851)) (node (node (lf 13624254603) (lf 1153054011731607728) (lf 13624254603) (lf 13624254603)) (node (lf 125905692598437) (lf 3342661) (lf 125905692598437) (lf 125905692598437)) (lf 35738222026797) (lf 6376054855)) (node (node (lf 81605370723245044522893318) (lf 68727329235005) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1400875) (lf 3309935) (lf 1400875) (lf 1400875)) (lf 17248559281) (lf 121510330736797)) (node (node (lf 954862087519273109) (lf 3318163) (lf 954862087519273109) (lf 954862087519273109)) (lf 105015105904807) (lf 50033081294923) (lf 16443547845))) (node (node (node (lf 1122313) (lf 62129856897071) (lf 1122313) (lf 1122313)) (node (lf 10551960965571011592206) (lf 3309867) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16577388711) (lf 114912858316945)) (node (node (lf 24740152582149) (lf 134705476960436) (lf 24740152582149) (lf 24740152582149)) (node (lf 56627600613383) (lf 3408207) (lf 56627600613383) (lf 56627600613383)) (lf 95509714816837451367415836) (lf 712729)) (node (node (lf 6420178585566483398790) (lf 69827243728991) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 129205167038635) (lf 3309943) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853765) (lf 69825364418639)) (node (node (lf 118209782161559) (lf 3358987) (lf 118209782161559) (lf 118209782161559)) (lf 97318524526737) (lf 128656686538890) (lf 16040911047)))) (node (node (node (node (lf 872488965) (lf 7047028777) (lf 872488965) (lf 872488965)) (node (lf 17044376608779) (lf 3277079) (lf 17044376608779) (lf 17044376608779)) (lf 483381) (lf 114912724033677)) (node (node (lf 110510650499205) (lf 140203907735727) (lf 110510650499205) (lf 110510650499205)) (node (lf 15100780689) (lf 3391797) (lf 15100780689) (lf 15100780689)) (lf 106115288719513) (lf 8855446076609772716176)) (node (node (lf 95118293082253) (lf 958569) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 3408225) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 6107521051)) (node (node (lf 97316510998665) (lf 9445881521099733975230) (lf 97316510998665) (lf 97316510998665)) (node (lf 11068532865973856010252) (lf 3473789) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12027736550504854511622) (lf 193520556818524))) (node (node (node (lf 13221601413) (lf 16846250187) (lf 13221601413) (lf 13221601413)) (node (lf 1286173) (lf 3440925) (lf 1286173) (lf 1286173)) (lf 7852171285) (lf 61029271330831)) (node (node (lf 2885787659) (lf 1657386792662171752) (lf 2885787659) (lf 2885787659)) (node (lf 29139809902597) (lf 3326271) (lf 29139809902597) (lf 29139809902597)) (lf 4228341787) (lf 7852433429)) (node (node (lf 17043571204103) (lf 139105067163835) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716705222823) (lf 3539301) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751548574) (lf 68725718556749)) (node (node (lf 10182981046451145187332) (lf 1157564759124213952) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 61027123585039) (lf 1425454) (lf 61027123585039) (lf 61027123585039)) (lf 12101532526851584983048) (lf 15705358564))) (node (node (node (lf 79187223900077411688054791) (lf 68726792429645) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 990878240020267148) (lf 3211559) (lf 990878240020267148) (lf 990878240020267148)) (lf 7986470967) (lf 122609439662223)) (node (node (lf 11476885643) (lf 8389566549) (lf 11476885643) (lf 11476885643)) (node (lf 99517413499013) (lf 3342663) (lf 99517413499013) (lf 99517413499013)) (lf 68723570860077) (lf 5839052823)) (node (node (lf 87420906365063) (lf 14020088513050675216444) (lf 87420906365063) (lf 87420906365063)) (node (lf 58827831877675) (lf 3457393) (lf 58827831877675) (lf 58827831877675)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 17044108140551) (lf 3416479) (lf 17044108140551) (lf 17044108140551)) (lf 131403384971407) (lf 58829040082955) (lf 1892455))) (node (node (node (lf 22541666164743) (lf 69826438324303) (lf 22541666164743) (lf 22541666164743)) (node (lf 10671546511) (lf 3440941) (lf 10671546511) (lf 10671546511)) (lf 35737953558569) (lf 132506252353743)) (node (node (lf 42334217707533) (lf 8523800631) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628540137479) (lf 3162451) (lf 56628540137479) (lf 56628540137479)) (lf 69823350956091) (lf 696393)) (node (node (lf 7600842271574581174406) (lf 14093884496544902529118) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1053944578930204810) (lf 3424633) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125907840311429) (lf 105785658228184424664186958)) (node (node (lf 963870386419859607) (lf 3293453) (lf 963870386419859607) (lf 963870386419859607)) (lf 132503030849705) (lf 59928551710733) (lf 15503777959)))) (node (node (node (node (lf 1409392645) (lf 7315742795) (lf 1409392645) (lf 1409392645)) (node (lf 50029859659787) (lf 3408153) (lf 50029859659787) (lf 50029859659787)) (lf 1532085) (lf 8117504253868195217548)) (node (node (lf 92919001391241) (lf 131407411798191) (lf 92919001391241) (lf 92919001391241)) (node (lf 15101075609) (lf 3359031) (lf 15101075609) (lf 15101075609)) (lf 101716973658265) (lf 185823505596500)) (node (node (lf 112710479093893) (lf 1693418338862825528) (lf 112710479093893) (lf 112710479093893)) (node (lf 57728185999399) (lf 3514795) (lf 57728185999399) (lf 57728185999399)) (lf 140200686117047) (lf 53332555817037)) (node (node (lf 7674638247921714299016) (lf 141304359002353) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318390243469) (lf 3383707) (lf 97318390243469) (lf 97318390243469)) (lf 127008023060679) (lf 17248821471))) (node (node (node (lf 7231862348606289805445) (lf 68727060930667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 51131384569883) (lf 3359007) (lf 51131384569883) (lf 51131384569883)) (lf 16443187381) (lf 12322920488879339945998)) (node (node (lf 5033287691) (lf 141303419363537) (lf 5033287691) (lf 5033287691)) (node (lf 55528357404677) (lf 3440961) (lf 55528357404677) (lf 55528357404677)) (lf 94905178124558541550600218) (lf 14295802005)) (node (node (lf 43432789811215) (lf 139654822969530) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318121808009) (lf 3457387) (lf 97318121808009) (lf 97318121808009)) (lf 1441187619047702584) (lf 105181121517887267174711324)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142328850567594852366) (lf 1687630) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 114912455598217) (lf 7047258149))) (node (node (node (lf 13355786375) (lf 110016382146554406048989228) (lf 13355786375) (lf 13355786375)) (node (lf 52228882915351) (lf 3326247) (lf 52228882915351) (lf 52228882915351)) (lf 93696104730989123407757334) (lf 8191291231262545068174)) (node (node (lf 1155085) (lf 68727329169461) (lf 1155085) (lf 1155085)) (node (lf 1026919682362613892) (lf 3260747) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 68723839311925) (lf 16577650887)) (node (node (lf 113811198713999) (lf 141304224768221) (lf 113811198713999) (lf 113811198713999)) (node (lf 10994736881380318609451) (lf 3178869) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042021381) (lf 69825498701911)) (node (node (lf 47830836371463) (lf 3514795) (lf 47830836371463) (lf 47830836371463)) (lf 7010555477762724118670) (lf 12175328519691929477130) (lf 7986864231))) (node (node (node (lf 22541666164741) (lf 69826438291503) (lf 22541666164741) (lf 22541666164741)) (node (lf 10671595665) (lf 3359023) (lf 10671595665) (lf 10671595665)) (lf 3825655849) (lf 132505178579145)) (node (node (lf 42334217805837) (lf 140204310323383) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218610196615) (lf 3293523) (lf 96218610196615) (lf 96218610196615)) (lf 35738356146207) (lf 6510157849)) (node (node (lf 1224988445433233416) (lf 14093884494345342271550) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59926403964965) (lf 3162491) (lf 59926403964965) (lf 59926403964965)) (lf 1026937276964839556) (lf 123710025162911)) (node (node (lf 13745439023113) (lf 3408145) (lf 13745439023113) (lf 13745439023113)) (lf 97318390276241) (lf 12249052438445024641036) (lf 62129454243881))))) (node (node (node (node (node (lf 90119) (lf 62129454227497) (lf 90119) (lf 90119)) (node (lf 10330428896601853558792) (lf 3178773) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030800529) (lf 114912724082885)) (node (node (lf 79791760605869319544422404) (lf 140203907735787) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15100797081) (lf 3522863) (lf 15100797081) (lf 15100797081)) (lf 3825639465) (lf 132506252353737)) (node (node (lf 112709673787531) (lf 135805122822326) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617059360903) (lf 3391835) (lf 100617059360903) (lf 100617059360903)) (lf 69823216705567) (lf 6241869899)) (node (node (lf 149534722326536) (lf 141304358756543) (lf 149534722326536) (lf 149534722326536)) (node (lf 59926403915789) (lf 3277179) (lf 59926403915789) (lf 59926403915789)) (lf 47833655336967) (lf 122609976598687))) (node (node (node (lf 4630814725) (lf 8255266891) (lf 4630814725) (lf 4630814725)) (node (lf 10404369013426501148682) (lf 3162395) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 3825639461) (lf 1695823)) (node (node (lf 7379382255801213173892) (lf 9372026984762366017742) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1008911880251736208) (lf 3506491) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 864792845361676440) (lf 696389)) (node (node (lf 7527046286980976582794) (lf 68727732002907) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920940896786378440740) (lf 3260771) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 140200551866543) (lf 68725718605853)) (node (node (lf 46730922074117) (lf 141304358772929) (lf 46730922074117) (lf 46730922074117)) (node (lf 95119165653132) (lf 3539327) (lf 95119165653132) (lf 95119165653132)) (lf 127007486173319) (lf 843877))) (node (node (node (lf 4764803079) (lf 59930564993069) (lf 4764803079) (lf 4764803079)) (node (lf 10478164980977407000588) (lf 3522847) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1499191) (lf 122609439695047)) (node (node (lf 9597722763) (lf 140753663541424) (lf 9597722763) (lf 9597722763)) (node (lf 10773348927599370608644) (lf 3178821) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16845856939) (lf 712775)) (node (node (lf 43432789794823) (lf 68727731888189) (lf 43432789794823) (lf 43432789794823)) (node (lf 828755251310133384) (lf 3244399) (lf 828755251310133384) (lf 828755251310133384)) (lf 12953575601) (lf 123709890863261)) (node (node (lf 117108525670533) (lf 3260675) (lf 117108525670533) (lf 117108525670533)) (lf 97318524510351) (lf 114362699792520) (lf 7852564517))) (node (node (node (lf 13355901063) (lf 62129856929839) (lf 13355901063) (lf 13355901063)) (node (lf 52228882882575) (lf 3522857) (lf 52228882882575) (lf 52228882882575)) (lf 12819292327) (lf 114912858317001)) (node (node (lf 42333143932939) (lf 138554908639444) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628003282983) (lf 3490125) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810925) (lf 794711)) (node (node (lf 113810124955783) (lf 139105000128732) (lf 113810124955783) (lf 113810124955783)) (node (lf 96218878664843) (lf 3228023) (lf 96218878664843) (lf 96218878664843)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 3490055) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959233624260750) (lf 129206509461643) (lf 6912794663)))) (node (node (node (node (lf 1138823) (lf 7584161865) (lf 1138823) (lf 1138823)) (node (lf 12416393353) (lf 3326229) (lf 12416393353) (lf 12416393353)) (lf 8855301943827497287824) (lf 112713566560397)) (node (node (lf 110511187370119) (lf 132507192058063) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953297049) (lf 3277107) (lf 12953297049) (lf 12953297049)) (lf 4362543129) (lf 8265082710607389065360)) (node (node (lf 86321394720901) (lf 974953) (lf 86321394720901) (lf 86321394720901)) (node (lf 1035923583082487942) (lf 3293535) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216607263) (lf 8255168603)) (node (node (lf 9731956873) (lf 140204578693311) (lf 9731956873) (lf 9731956873)) (node (lf 11068532857727317475340) (lf 3391869) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12027664488512367419398) (lf 1144036915261587614))) (node (node (node (lf 11074084997) (lf 16846282987) (lf 11074084997) (lf 11074084997)) (node (lf 102265185861787) (lf 3326235) (lf 102265185861787) (lf 102265185861787)) (lf 7852236853) (lf 61028197556239)) (node (node (lf 1138699) (lf 62129856946281) (lf 1138699) (lf 1138699)) (node (lf 29140078370853) (lf 3211583) (lf 29140078370853) (lf 29140078370853)) (lf 4094124059) (lf 6241820693)) (node (node (lf 17043571204107) (lf 13946306040904549089338) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318121824421) (lf 3424613) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833759) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 141303419248833) (lf 46732801187861) (lf 46732801187861)) (node (lf 61026049810471) (lf 1294366) (lf 61026049810471) (lf 61026049810471)) (lf 1646665) (lf 1892581))) (node (node (node (lf 2617434119) (lf 68727060930637) (lf 2617434119) (lf 2617434119)) (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (lf 7986421815) (lf 122609439694991)) (node (node (lf 10403045515) (lf 140753663295664) (lf 10403045515) (lf 10403045515)) (node (lf 99517145063557) (lf 3211591) (lf 99517145063557) (lf 99517145063557)) (lf 35738222026781) (lf 7986733143)) (node (node (lf 87420906365067) (lf 68726792364093) (lf 87420906365067) (lf 87420906365067)) (node (lf 32438747504683) (lf 3375473) (lf 32438747504683) (lf 32438747504683)) (lf 1153027620231119024) (lf 139103053652125)) (node (node (lf 954862087250813060) (lf 3326211) (lf 954862087250813060) (lf 954862087250813060)) (lf 96218744414351) (lf 58829174317131) (lf 16443547813))) (node (node (node (lf 13745036271623) (lf 69826572574799) (lf 13745036271623) (lf 13745036271623)) (node (lf 10551960982613777399830) (lf 3326251) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16577388695) (lf 123709085573321)) (node (node (lf 42332338626565) (lf 2023543) (lf 42332338626565) (lf 42332338626565)) (node (lf 30239724199943) (lf 3457359) (lf 30239724199943) (lf 30239724199943)) (lf 1564735) (lf 6510256201)) (node (node (lf 7600770206283894702214) (lf 69827243663455) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 129204227498123) (lf 3342711) (lf 129204227498123) (lf 129204227498123)) (lf 125907571875973) (lf 52232641437727)) (node (node (lf 100615985488007) (lf 3522827) (lf 100615985488007) (lf 100615985488007)) (lf 132503030849709) (lf 1679437) (lf 16040911015)))) (node (node (node (node (lf 1409359877) (lf 1925227) (lf 1409359877) (lf 1409359877)) (node (lf 32437673631771) (lf 3293463) (lf 32437673631771) (lf 32437673631771)) (lf 483383) (lf 121510062301325)) (node (node (lf 92919001325701) (lf 132507191861423) (lf 92919001325701) (lf 92919001325701)) (node (lf 15101075613) (lf 3424565) (lf 15101075613) (lf 15101075613)) (lf 101717107875993) (lf 712789)) (node (node (lf 112710479126669) (lf 7852597305) (lf 112710479126669) (lf 112710479126669)) (node (lf 31338833174565) (lf 3440993) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117051) (lf 8255135771)) (node (node (lf 11879456909) (lf 9445881521099197104318) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 3506557) (lf 97318390292645) (lf 97318390292645)) (lf 118211393167559) (lf 141302345490653))) (node (node (node (lf 11074183301) (lf 16846250155) (lf 11074183301) (lf 11074183301)) (node (lf 15944730714125) (lf 3473693) (lf 15944730714125) (lf 15944730714125)) (lf 93091568025198314593222676) (lf 12322920488879339946054)) (node (node (lf 5033271307) (lf 202317723713644) (lf 5033271307) (lf 5033271307)) (node (lf 55528088969221) (lf 3350935) (lf 55528088969221) (lf 55528088969221)) (lf 3959775259) (lf 14832804037)) (node (node (lf 25839664226311) (lf 140204578791611) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318121824393) (lf 3424615) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 51132995575837)) (node (node (lf 10182981059645284720644) (lf 1157564758318907584) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11142112669538808283150) (lf 1572928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 114912455614661) (lf 1876069))) (node (node (node (lf 9597689991) (lf 68726792429613) (lf 9597689991) (lf 9597689991)) (node (lf 1302559) (lf 3227943) (lf 1302559) (lf 1302559)) (lf 3691307031) (lf 131405532684431)) (node (node (lf 13624369291) (lf 8389566517) (lf 13624369291) (lf 13624369291)) (node (lf 125906229502117) (lf 3424585) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860061) (lf 7986667543)) (node (node (lf 96216999387271) (lf 14020088513050138345532) (lf 96216999387271) (lf 96216999387271)) (node (lf 32438747488267) (lf 3482023) (lf 32438747488267) (lf 32438747488267)) (lf 42336097181701) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 3424517) (lf 30238650343447) (lf 30238650343447)) (lf 105015105872015) (lf 50033081278475) (lf 7449944167))) (node (node (node (lf 13745036271621) (lf 69826438324271) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819095703) (lf 3457325) (lf 12819095703) (lf 12819095703)) (lf 35737953558553) (lf 123709085573265)) (node (node (lf 24740957888517) (lf 7986667575) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912192706764806) (lf 3195219) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738356211759) (lf 5704851481)) (node (node (lf 7600842271574514024582) (lf 14093884496544902529086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1053944579064422538) (lf 3449251) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 954875284611965060) (lf 105785658223678075989245982)) (node (node (lf 963870386017198214) (lf 3326221) (lf 963870386017198214) (lf 963870386017198214)) (lf 132504104607919) (lf 59929625468997) (lf 1108016365720617126)))) (node (node (node (node (lf 2483134469) (lf 7315742763) (lf 2483134469) (lf 2483134469)) (node (lf 50031738740763) (lf 3424537) (lf 50031738740763) (lf 50031738740763)) (lf 1532087) (lf 936861435992506508)) (node (node (lf 110511187435657) (lf 140203773452495) (lf 110511187435657) (lf 110511187435657)) (node (lf 15101075601) (lf 3424567) (lf 15101075601) (lf 15101075601)) (lf 106115288604825) (lf 1761493)) (node (node (lf 112711552835717) (lf 2056315) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727112241161) (lf 3539297) (lf 57727112241161) (lf 57727112241161)) (lf 106115691307167) (lf 68725987057755)) (node (node (lf 1220629) (lf 141304359002337) (lf 1220629) (lf 1220629)) (node (lf 792728653582860428) (lf 3408255) (lf 792728653582860428) (lf 792728653582860428)) (lf 118210990497927) (lf 15101305041))) (node (node (node (lf 1105927) (lf 62129722712141) (lf 1105927) (lf 1105927)) (node (lf 33537050976269) (lf 3408159) (lf 33537050976269) (lf 33537050976269)) (lf 12148056213) (lf 12322920488879339913230)) (node (node (lf 2885902347) (lf 141303419363505) (lf 2885902347) (lf 2885902347)) (node (lf 55528894275589) (lf 3473729) (lf 55528894275589) (lf 55528894275589)) (lf 12819325099) (lf 16443416725)) (node (node (lf 43433863553039) (lf 2072701) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716168319113) (lf 3506539) (lf 101716168319113) (lf 101716168319113)) (lf 175926223028284) (lf 123709890928845)) (node (node (lf 117108525703317) (lf 3195139) (lf 117108525703317) (lf 117108525703317)) (node (lf 11142328850567594819598) (lf 1835104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 114362699792580) (lf 7852630117))) (node (node (node (lf 10134610055) (lf 110016824868412175078228012) (lf 10134610055) (lf 10134610055)) (node (lf 34636696870927) (lf 3408169) (lf 34636696870927) (lf 34636696870927)) (lf 12819308727) (lf 8781587041621250719886)) (node (node (lf 15944059559947) (lf 13724936101521842143284) (lf 15944059559947) (lf 15944059559947)) (node (lf 1026919682631049348) (lf 3293515) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738221912093) (lf 14430036119)) (node (node (lf 96217938911371) (lf 1153060609606975708) (lf 96217938911371) (lf 96217938911371)) (node (lf 10994736874783114616842) (lf 3277173) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 11953868503918762827780) (lf 53332690001951)) (node (node (lf 47832447049751) (lf 3547567) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 12175328519692063694858) (lf 7449927751))) (node (node (node (lf 22541666230281) (lf 61029808201775) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953313437) (lf 3408175) (lf 12953313437) (lf 12953313437)) (lf 3825655833) (lf 114912724066449)) (node (node (lf 81000834017446539126980612) (lf 140204310192311) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005338443943) (lf 3342675) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956079) (lf 794649)) (node (node (lf 1224988445433233416) (lf 141304358985975) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538124898317) (lf 3187075) (lf 33538124898317) (lf 33538124898317)) (lf 1630279) (lf 140202833862863)) (node (node (lf 1677910037) (lf 3440913) (lf 1677910037) (lf 1677910037)) (lf 132503030833321) (lf 12249124496039062568972) (lf 7047274537))))) (node (node (node (node (node (lf 141837671120900) (lf 7047258185) (lf 141837671120900) (lf 141837671120900)) (node (lf 10268893333) (lf 3227925) (lf 10268893333) (lf 10268893333)) (lf 132504104607889) (lf 121510062301387)) (node (node (lf 92918464454791) (lf 132507192090831) (lf 92918464454791) (lf 92918464454791)) (node (lf 15100797073) (lf 3162419) (lf 15100797073) (lf 15100797073)) (lf 3825639449) (lf 123709085524113)) (node (node (lf 95118293049483) (lf 7986913385) (lf 95118293049483) (lf 95118293049483)) (node (lf 127005338427527) (lf 3539291) (lf 127005338427527) (lf 127005338427527)) (lf 34638307647519) (lf 8255152219)) (node (node (lf 79724190736521) (lf 140204578889967) (lf 79724190736521) (lf 79724190736521)) (node (lf 59927477723149) (lf 3309947) (lf 59927477723149) (lf 59927477723149)) (lf 56629748359175) (lf 140202699579551))) (node (node (node (lf 78582687194285503361908741) (lf 8255266859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 87421711769739) (lf 3244315) (lf 87421711769739) (lf 87421711769739)) (lf 3825639445) (lf 52232104534087)) (node (node (lf 7379454313395251101828) (lf 8855513644349823500462) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1008911880251703440) (lf 3522875) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1531963) (lf 958549)) (node (node (lf 7527046286980775231620) (lf 69827243499579) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10920940888539839889416) (lf 3309923) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 140200551866527) (lf 53332555767885)) (node (node (lf 46732801155093) (lf 141304224686305) (lf 46732801155093) (lf 46732801155093)) (node (lf 96768634421388) (lf 1179664) (lf 96768634421388) (lf 96768634421388)) (lf 1035941177416278150) (lf 876645))) (node (node (node (lf 1543626759) (lf 68727060930661) (lf 1543626759) (lf 1543626759)) (node (lf 10478164998020038606868) (lf 3178789) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 4228325431) (lf 131405532717255)) (node (node (lf 10403029131) (lf 132507124760752) (lf 10403029131) (lf 10403029131)) (node (lf 99517413531813) (lf 3260741) (lf 99517413531813) (lf 99517413531813)) (lf 16845856923) (lf 974935)) (node (node (lf 43433863536647) (lf 68727329366109) (lf 43433863536647) (lf 43433863536647)) (node (lf 828759099802173576) (lf 3260783) (lf 828759099802173576) (lf 828759099802173576)) (lf 17248559295) (lf 139103322218653)) (node (node (lf 810733705035423876) (lf 3285391) (lf 810733705035423876) (lf 810733705035423876)) (lf 131403519221931) (lf 114362699776136) (lf 6778560549))) (node (node (node (lf 13356032135) (lf 69826572574823) (lf 13356032135) (lf 13356032135)) (node (lf 52231030431759) (lf 3244331) (lf 52231030431759) (lf 52231030431759)) (lf 16577454263) (lf 123709085573325)) (node (node (lf 42334217674763) (lf 138554908639412) (lf 42334217674763) (lf 42334217674763)) (node (lf 30239321546759) (lf 3539277) (lf 30239321546759) (lf 30239321546759)) (lf 68723570810909) (lf 6510272537)) (node (node (lf 113811198697607) (lf 140754468896988) (lf 113811198697607) (lf 113811198697607)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342661) (lf 52232909873183)) (node (node (lf 100615582834823) (lf 3178761) (lf 100615582834823) (lf 100615582834823)) (lf 97318524526761) (lf 128656686547147) (lf 108203214782563847118569510)))) (node (node (node (node (lf 9262121092) (lf 7584161833) (lf 9262121092) (lf 9262121092)) (node (lf 828746454143238280) (lf 3211543) (lf 828746454143238280) (lf 828746454143238280)) (lf 8855301943827363070096) (lf 121509793849485)) (node (node (lf 110512261111943) (lf 132507192058031) (lf 110512261111943) (lf 110512261111943)) (node (lf 15100780697) (lf 3309875) (lf 15100780697) (lf 15100780697)) (lf 3825541145) (lf 8855446076609906966672)) (node (node (lf 95117487743109) (lf 7986815033) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035927981128999046) (lf 3318163) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 96114251527134608856891438) (lf 6376087579)) (node (node (lf 97316511015049) (lf 9445881521099734106334) (lf 97316511015049) (lf 97316511015049)) (node (lf 11068532865973856059404) (lf 3416479) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12027736546106405347334) (lf 1843297))) (node (node (node (lf 13221568645) (lf 16040943819) (lf 13221568645) (lf 13221568645)) (node (lf 102265051635850) (lf 3375389) (lf 102265051635850) (lf 102265051635850)) (lf 3557072917) (lf 61029271330887)) (node (node (lf 1006739467) (lf 1657386792662171752) (lf 1006739467) (lf 1006739467)) (node (lf 24741763391493) (lf 3244351) (lf 24741763391493) (lf 24741763391493)) (lf 8254890043) (lf 7852433477)) (node (node (lf 25839664226315) (lf 140204713140459) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716168335525) (lf 3457381) (lf 101716168335525) (lf 101716168335525)) (lf 140200551768223) (lf 53332555702301)) (node (node (lf 46732801122309) (lf 1157564759124345056) (lf 46732801122309) (lf 46732801122309)) (node (lf 61026049810447) (lf 1376296) (lf 61026049810447) (lf 61026049810447)) (lf 4899528713) (lf 1925349))) (node (node (node (lf 4764917767) (lf 68727060930605) (lf 4764917767) (lf 4764917767)) (node (lf 10537312397) (lf 3326245) (lf 10537312397) (lf 10537312397)) (lf 4228309031) (lf 131405532717199)) (node (node (lf 11476787339) (lf 2007157) (lf 11476787339) (lf 11476787339)) (node (lf 125906229469349) (lf 3260743) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311931) (lf 6376054807)) (node (node (lf 96216999387275) (lf 14020088513050675347548) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841543503883) (lf 3408241) (lf 25841543503883) (lf 25841543503883)) (lf 1613893) (lf 1135030266232471708)) (node (node (lf 954862087519248516) (lf 3350935) (lf 954862087519248516) (lf 954862087519248516)) (lf 131403384971431) (lf 43435877294091) (lf 15369543845))) (node (node (node (lf 22541129293831) (lf 69826572574767) (lf 22541129293831) (lf 22541129293831)) (node (lf 10551960982613777399822) (lf 3375405) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9076653869361651826838) (lf 132505178595529)) (node (node (lf 24740957921293) (lf 8523800679) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628540203047) (lf 3490127) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244527) (lf 794709)) (node (node (lf 7600842263877932630150) (lf 69827243532351) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816082649227) (lf 3375481) (lf 102816082649227) (lf 102816082649227)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 118208171532423) (lf 3178765) (lf 118208171532423) (lf 118208171532423)) (lf 106114751783081) (lf 59929625469003) (lf 16577781959)))) (node (node (node (node (lf 2483101701) (lf 7449976939) (lf 2483101701) (lf 2483101701)) (node (lf 50029859676187) (lf 3326231) (lf 50029859676187) (lf 50029859676187)) (lf 168229171806260) (lf 121509793800333)) (node (node (lf 110511187370117) (lf 140203773485263) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953264273) (lf 3506485) (lf 12953264273) (lf 12953264273)) (lf 106115288703145) (lf 745557)) (node (node (lf 112711552868493) (lf 958521) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 3473761) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372719) (lf 104576584825608357357895706)) (node (node (lf 14026940557) (lf 9445881518900173848766) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 3539325) (lf 97318390292621) (lf 97318390292621)) (lf 127007486189767) (lf 15101321437))) (node (node (node (lf 13221666949) (lf 15772246187) (lf 13221666949) (lf 13221666949)) (node (lf 33537051025421) (lf 3490077) (lf 33537051025421) (lf 33537051025421)) (lf 12416622757) (lf 12322848423038629232654)) (node (node (lf 1812062219) (lf 202317723713640) (lf 1812062219) (lf 1812062219)) (node (lf 29140078338053) (lf 3375425) (lf 29140078338053) (lf 29140078338053)) (lf 8254873643) (lf 16443482325)) (node (node (lf 43431850270727) (lf 139654890217658) (lf 43431850270727) (lf 43431850270727)) (node (lf 101716168335497) (lf 3539303) (lf 101716168335497) (lf 101716168335497)) (lf 1441187619047702584) (lf 68725718556701)) (node (node (lf 10182981059645553156100) (lf 1157563658807279808) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11142328850567594852390) (lf 1638472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 110514274869385) (lf 7315726437))) (node (node (node (lf 10134560903) (lf 59930162339885) (lf 10134560903) (lf 10134560903)) (node (lf 17044242358287) (lf 3260711) (lf 17044242358287) (lf 17044242358287)) (lf 7986405415) (lf 131406606491791)) (node (node (lf 13624500363) (lf 7852564565) (lf 13624500363) (lf 13624500363)) (node (lf 125905692565637) (lf 3539273) (lf 125905692565637) (lf 125905692565637)) (lf 35738221977645) (lf 14967038151)) (node (node (lf 113809185431687) (lf 14020088509751603462204) (lf 113809185431687) (lf 113809185431687)) (node (lf 58827026554891) (lf 3506545) (lf 58827026554891) (lf 58827026554891)) (lf 46734412128261) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (lf 131404458746023) (lf 12175256455500821782538) (lf 7047274567))) (node (node (node (lf 22541129293829) (lf 61030076637231) (lf 22541129293829) (lf 22541129293829)) (node (lf 8191210140077751713934) (lf 3506477) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362543159) (lf 132505178595473)) (node (node (lf 42333143932933) (lf 13798732086115580952630) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912193109417990) (lf 3227987) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356211743) (lf 696345)) (node (node (lf 1187857) (lf 14093884496544902398014) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 3473785) (lf 1417261) (lf 1417261)) (lf 1026932878649892996) (lf 123710025162959)) (node (node (lf 963870386419851398) (lf 3211535) (lf 963870386419851398) (lf 963870386419851398)) (lf 132503030849681) (lf 59929625468941) (lf 7584161895)))) (node (node (node (node (lf 4630618117) (lf 8255299691) (lf 4630618117) (lf 4630618117)) (node (lf 10404224882845128286218) (lf 3473689) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 12483739828) (lf 990906280989769868)) (node (node (lf 110512261177481) (lf 140203773452463) (lf 110512261177481) (lf 110512261177481)) (node (lf 864778000343957648) (lf 3473719) (lf 864778000343957648) (lf 864778000343957648)) (lf 864792845495992488) (lf 1753300)) (node (node (lf 112711552966797) (lf 69827377979499) (lf 112711552966797) (lf 112711552966797)) (node (lf 57728185999397) (lf 3162467) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117039) (lf 53332555816989)) (node (node (lf 15944596496389) (lf 141304359002305) (lf 15944596496389) (lf 15944596496389)) (node (lf 96768634470564) (lf 3441023) (lf 96768634470564) (lf 96768634470564)) (lf 127007083520135) (lf 17248821469))) (node (node (node (lf 1006706695) (lf 62129722712109) (lf 1006706695) (lf 1006706695)) (node (lf 51129237020685) (lf 3440927) (lf 51129237020685) (lf 51129237020685)) (lf 16443154597) (lf 100949364644899552838074382)) (node (node (lf 5033385995) (lf 132507191877809) (lf 5033385995) (lf 5033385995)) (node (lf 10773132750418941878276) (lf 3506497) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12819325083) (lf 1098999269653250196)) (node (node (lf 25840603750411) (lf 68727732084845) (lf 25840603750411) (lf 25840603750411)) (node (lf 6789194545579406164104) (lf 3178861) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 175926223028280) (lf 139103322218709)) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (node (lf 91277957943849737030778894) (lf 1966192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 936859236700815496) (lf 7315693637))) (node (node (node (lf 11208351879) (lf 1957999) (lf 11208351879) (lf 11208351879)) (node (lf 52228882915343) (lf 3424553) (lf 52228882915343) (lf 52228882915343)) (lf 12416639143) (lf 8781650092566125297806)) (node (node (lf 24740152582155) (lf 139104664461525) (lf 24740152582155) (lf 24740152582155)) (node (lf 1368103) (lf 3342667) (lf 1368103) (lf 1368103)) (lf 68723839311917) (lf 16577650839)) (node (node (lf 113810124955787) (lf 140754468946164) (lf 113810124955787) (lf 113810124955787)) (node (lf 10994736881380184383498) (lf 3309941) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 11953940565910847266820) (lf 69825498701903)) (node (node (lf 10256777044238889312262) (lf 3358983) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8781442908838841073806) (lf 129206509478091) (lf 7449927719))) (node (node (node (lf 40133852274697) (lf 69826438094895) (lf 40133852274697) (lf 40133852274697)) (node (lf 15100797085) (lf 3440943) (lf 15100797085) (lf 15100797085)) (lf 35737953542185) (lf 132506252353741)) (node (node (lf 81000834017453136196747268) (lf 139654554501334) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100616656707719) (lf 3178841) (lf 100616656707719) (lf 100616656707719)) (lf 69823350956063) (lf 598041)) (node (node (lf 1224988445433233416) (lf 141304358985967) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59927477723179) (lf 3195259) (lf 59927477723179) (lf 59927477723179)) (lf 47834058006599) (lf 123710025097375)) (node (node (lf 1677910025) (lf 3457297) (lf 1677910025) (lf 1677910025)) (lf 132504104607917) (lf 12249124504285601153036) (lf 57731273269289))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c29f89b9138a2ae44dd89c713a6281457c8b8d0d5206dc26d8c8a8d5b230c5df41db9572274c5c68ab713c228ec11a80b1003601b435681da83f72c6c51041db846a02c400d806d02f207ec00382711372270438789bb1386281451381db044533064a989570e2a20644968223170e32fe5878a2a997b04ec0c14cbb836208d413f8baa99731a145db4cb7836208d45d58cb5851e2ea2659c1b1046a32be5d58293174d327655b8c97973628ea644c9e113f1146e16582c70a3531e61118caf0d35319e5d782f91765311e17183b49633270400346ad8d5a001a584c89311892bce0c18aab989e14da554c9d913fe060a28dc5150a9a125c475893112bd145628a851b083d087e4d488cc836308d45d581b1176a087c5de4a2d903224b2503c00704461bc663389c08dcf221c44687b284f7273c51642219122232210fc28d0dfa2ea20edc413191106c613d8177177a08d4058801b0a6a076c0d881f9054e09541108c97178208d45d580b10422067406d84ad0856094c10f874d144a2ee44dd80f309d72aa42754221957e276c58c82210e122bcc37341b181b60674108823517562ef413d81db0162006c5d48279175a06c463c8abf13b62c6462386f08e772c2439d41b1978208d45d582110036067406d84ad0856094c0d8874d140e2ee44e180f3155613aa110c7930e1e088465786e698e32d9c57b4c478e32094a0edc1db0dfa2ef20edc1db046a2eac5d48279175a006c058827b177a08440ce80db095a10ac62382530362105c38c8a0509ee26ec37889b9144a2c44003822313c204cc0ec8757147609c20edc23517562ea413c8bad003602c413d8bbd18f22adc55f89e113b628ec58c86f10e521c2457986ad03661a6c0038a050eba04cc0ed89bb04e2289425982228de332743ae879284f708d45d58211033a036c13d82528d5b1c2435689b90de22702579c7090d5a2bcc57b86f19376270c5028a270446104c0db4291911631c213dc23517562e9c13d8bad05222ed41458ba90de22ef2619cbb118662eba658c893119132be57b8c6796ce289a5bdcb7d16f51bc638c82350162006c63384ad08561bc2623c42b095a311a378c6f1040606dc50289bb144a2a1c11184170eae13dc656c79318ae14fa655cb1b157d319e11a87190162006c63346898d122eda654ca87082d31a620b8c47950e2a2c4dd89c3140a289c6234c678de2080c633854115e62bdc55f89bb1386276c5028a27163206dc3c9826118d1311e62381b6994f31642a04c6784061b9c6338540843b10cc35981b7140a26ec5438af3082e087434d4ca59412328e5f880069487276c5214ca18f06224432c4c9f89ee07641384c9d8f261aa43ab81b319371a6c5028b7d15e531e663c85410a7a1a5c10e8427088e06cc20b8a0516fa2a1a64cc88f11121eca63cc5410a7a109c2598c78814302845d74c978a8214f423a84810966318c10f46e78dce1bc434d4c95989e14f2649c5411923314445c4c8f8a7a3236627818299171a6c0db87150866254a644c1b709721acc4a94c87962e32165aa89fe9907060c640c541189f313c4ff4c7f963a14f463ec9dd158131ee50f8a6196aa298263cc223187606c263bc9bb15e61a6a63ac851116a31ce621879298e322143d94c6f93c22e644bc4c6d87762c44635cb9b14f50246048800e98d3104c21382230a76319e3ab8c6595821e4c4ee8b1c98c7105c630ca2716ce2a2a62fcb5516a531765dd8891177d316e219895698b330fc4ab4c57957e315658d8b1898a714f4628cb53189f2d5455e4a1d96ea28724c9c7791326265c4168938989b2d641948a6593ba2992625cb9b173131265c78b8c988f1a5c1114c4581262eda621cb5316aa2c5a620c993178530fe5c68b8f157130f604d8bae93e3271c4f84c3b944a2df45024c39902222e261bc5670b8d30d6270853c98670b241d34c318efa228c0ad86750cc130be1ce8bb08a5714942954c2d979617ac06b83e498571cfc34f4c298efa228c4ca4c2789ba30741628a8716fa291a612c77d0cea1e8a611c98f132e24c4295c52b083d26364c6898907c530860cf81a317e5307e2aa855117e7001c5f9869a983b13642668416983705540a7800e983304ac0ad826f0ee22eea60bc41715122a2c4df89c314a6299c60b83b707760bd413287e312f5305e1af87a9104e0bd44bc8265077930561aa813f0775304e03e8baf18230ff44664c0f880a2332606c899113e1eca605c003002e0e4c1c4883f06c130261c78c07946a29d65aa8a748b3f171c2e285650ace1ecc2cf800e980b19e42e385c50f46158c36b869e98071fac3d9451f8a3e2eca570cb8f15c130060ad819a97ff28dc58d8b9497fb23245df4bfb964e1eaa5fcc34d07752fde5be8b5a97eb001c4e589c897e72be45f8cb4913892fbe4768bed931e2f0a24bc491092e107a5f5c88917652fa65c78a3097cf28ec5cd8b1097cb224c5e14be38b8a171c2b185650d3e166c2b3859d0f66003c2f180d897c30a1c5d34bdf82060d941d04bdd8bbe187a5edc26f008e077a5ecc6bd088223aa17ecbaf05fa2eca5ebc6650ace19645eac5e1001d0d161a28bae97a716542b4869e97a318843208622979f2ebc5d882cb074d2f3633e85650c452f2e06885ea97930e941d383c506e92f1e32c866101a217a25e2c8511171) (q (ReplayFast.packedGroup 6 0xa4c055868503f202a4663833d07fa0e9a688c13d1905331e0558685052607e40548ba71a2219cc5dd806b04fe2eb46c68cc71b062eca6c6c3fd1189360e27d8cab197902ae6c183fd015623326c5c099011e003a675c419083a11746718374838b0f7c5d940ab9b0635ec0e28293174e360c5dd8ceb13422f0c4d68bb500d602ac0de8ba91b0e359a675c3fd19d502ae0e28d83119633ec2f58d791b1602ac016800f011e15dc35f41c59b060ff446581c5118e1b9c6c5c2cb015507166c188cb037a07145d4800f011e362637f8bb69a230a546884d87935a34426c2c65b0cc220bc2f44d838526232c6c181bd038a1aec0548d6d001d360e6bf8293174e232c67d806b0d7e00bc00780591b0602346c28bbb1b0e26843d1829504fe1d445da8bad027632f44fc89e11476094c108823104de12fc26184fb17ca0f961f28bb29b0f2eec5d48293174e1a745e18d870f4609fc3c64d87935a2ed42468d679a56359a6c2c569119600bc007805b1afe1b9c330879b1185360e1498d81851e02a26bfccfb11960154007802f00561afa465c293020e0a3c006800b0146232c1fe80cf074535f6138826f03a6281a378c6f1000d27065b389c09aeb23444ab48cb801a002c67d80a50146232c1b68d750f660b2c2b487d09aeb041c005800d014a028c6ba86851af61fac2de86bb04a535ee1fe88c691970ff43428d75020e03646bd85630ad216dc6be85e70f662234465879b178d35f641788c69af70ff42de83a1118e0b2c3f5882f0f6535e633f861e9aef15a42db86e70cb935d60698107001a002c149828f01460ff41d14d738fea1eca67dc28f19f52c964e38b249ae32ecc09e84fd191d351e666826e99f71ae467d83fd080202a43428d471adf028c6b6c05b0b79351e6a386bd001600b4055c253074a09fc2618230815302ac00480a899f7351c35e8cfa9ad71a6c5078d6197022bd24e4c7ab1392001a67dc25319f6358266ac53b19aa35526b4c7711acf09fc5d64d65827a13f45794d638e4224844a94d5182761dc46a84d6184a609fc11884c30745357e4d689a1176a2f0c2468d5d89fa3522473c7cd087e269c4734d5b887e0b6a6acc48d1a91351e1478029020e003c02d81130d72351c0478a5b9a9a2eda4e7c9cf14b5355e5448b81141d35564bc897b123e24846a9c8f111de2fda6a8c17d13f22784574863d0c7616046a7c57f1a69353637f8ba89a970d8c1ed4d49995606126a3c0ab0d0a16f26a2c4fb04dd350e41a893a9a83246c3f182f69a7f18ec644c17f19122ba269ec41706be2a2c69dcb6714cd34e61f68bbe9a6f00a40074095811602540074d358b9617345fbc69b0f562fdc57c4d338f022652698c871116534be4ca8bc29a5b13842a04d2b997a13fc655ca01195614fa694c0db01e6349e1d38bb089cb216427283929a4b0b8428483bc9a470d3428183ba9a4330ac49788f90f65257646f895c964b2c943d54d1f96461eaa68ec77f1775346e2bf863c8933126420f4d198b96173c60f4d1785be1fd268ac7490d3d344e3b184ff04dd34462468bb49a1f12345d44d0d811a025c0074d0b9396282a684c593000e2b345c089bc8cd304e409d86689a0f02040c1466997762ecc334889507da2322548ca910d36273c57e4d05951a105a663c3fd198d2c261f98b089a0733341344d01977633fe3348bd499db0ff41b28889111e33b25eac6230c3e00bc5ea4cfd932e2f0a5f8cbf1082d33ee06983a298030fc46004cf990be21b4671852f178502460a68090948b277452249cd800e273c4e6489d913a2f0a4dfc9bf159933de3f687b299eb14a420f4cf3882e1eac5468bf796922c92543cbf7150d322e6458a7a968f271c5a34cf186ca0f825f8c00717e22a32677c3e1176533b63d982cb07412c9e43888b6932326445e149c993922c3c593421d843a2ee2607cc0f175d33ae41883a297cb13fc27d8be499d32904576cb5515d9339e3b0826e99cb1aa464d4ad596ea2b52671c3e707c60f8417c8363083d338616587b2998b27846624cdf80e2337609b818297cb2f945d94cdb8cd22eea66cc75f12f5331e44788890f660b2c663834099af1e944414cd598962ada669c18319a3321c3c94ca5994a06d2667c6690bbe1872666cc9713f1332e20b8cc9939e2a42663c3cf0741331651d826e9987129c20f4c9b993606d2660cb9b15d108862008220997703f465bc00713de32ce5be89b899172e6c55b4c698d9e077a11ac76309fe08d43c9428197520a045d34b5393b22d4c45c4bdd90da22da512c36717650a2e32d8bba846b2f9c1364153974e2eac1458ba88123054c0074087810e02420d8ca7b17362d3200dc235175606c414a801a9387203c45849bb8fca0bd210ecbdd1775076e0c183bb033b31ac4fc401b996e2ed40d88235175602c4108801b033a036c65d8bad04a61c643a3874117821a7c360848d03b612cc27f84f7043a31a426d8541187e33020edcbb5036208d45d5819d01b60844129801b016232dc65d8bad0e321d1c5e087410d3e123436089c303b626ec29f4a21919a2efa0edccb719762eb411a8bab033a036c10882530e3206c43a38bc10e821a7c3608bb5196612344e1853b03b62bca4ddc4ad085631a40ea8ab713c228ec138870f044628944dd8a050d5206da4e1ccb3176a08d4058801b0266) (ReplayFast.packedGroup 6 0x122c4d08bc30a460e745d984fd01562eac4d38bc109c214e455d89d716e62ae44e98b8d156e27845cc8bb90e72003400586730d421a7442f86e7111a191c3da85a91aee35540e387d1119e254c4b5891b0ffa1b0c65a41c7841a02ac47382d50d7e08240e343a1935a2ed424589a1178613f44d38bc109c214e455d89d714be2adc4f08b990ce61a84342885f0dce1ed46aa87510cb6032c06b83a105561f3c1958813111316f45db46858f3619821f0c0f102f50e76006800b0ce60fb444a816106ca0f841ef8465061e1eb43d887f3178e19743bf80cb0a66106c16d839c813702ac5d5820d134e2f044d68bb509c226845e1806b07fa1a145dd809b174e22245d480950a46296c5dc80f11b2f32540c24d958b5222344634d9391960612444c685177622245dc85231b1636226bdc7251abf085c1244cff9a6e33fa14fc255053d33c642f86e70f6a335252dc4ed09fe13f45d68bb302be2254678488981562eac1068685177601ac04d8ba701e2357c5d988950ce635ea04dc09b013e296a342c88917521a146c44d8f88ce1fd26bcc00b1af11a166c7862507fa1a74342808f1b2316f42d587eb118d363e10688891752361c1fe80ab1756269c5e089ad176a13840358d890d0a027c2b48ba71a222ecc64c88c69b1b2b8c5aa8b92996b247c4908bf6911308343d0888898c3105c630822491130ff4463809500d608344d68bb513422f0c0558bab134e2f04270809b174e22245dc80f11ae22ecc1b283fd196935c627e813d15d332540be488981562eac10689a7178226b45da84e113422f0c035867f11122ea404a809b02162e9c6bd8ced1ae1222633f83fd118e08346c381f90cfe18940558bab134e2f044d68bb509c226845e1885f1112188c30f802f0ac615bc2e4882f193217ac5d9800d09fa029429d8ab7050e27845d68ae91b0305246a8c7710c752226312806b0216045c5d38d6517663264444856f0bd618626a6c673182133d627e897886cf1a6c6b08a52841b0d9c1fe88c51b0219fc5dc80ab17561a2c5d380f10ce62eec1b38cf5176e0ff4350806b10be36343da82cb041a2ecc5848bc31aa22eb414283a7005235e4091420d86ce36341658d8110be19fc5dc80ab17561a2c5d380f10ce62eec67a8bb707fa01ac09e817d13f2278453d8d4d041a0a1414d8341175a2ed416f84fb077936366c0867f177202ac5d5868b174e19cc5dd836719ea2edc1488c991b1a2eca69dc69b06be34ec57b4d8d80d603c409e817d13f227845cc8bc310be1bfc5d4828505362eb45da850d0ee234ac488897a9b0330441b34d79801a029267ac3fd19e9353e34d8af91692074c4e280069477085c1098c1e937318ec6a7863c92c3045c311478d92c22f021b3cbaf01562eac350806b06ce2eec4dc8ba70f1a35e43428bb701520a1414d8bad176a04ec0c189fd13ae297c46283ed176613ec245881306522bcc51d82e10eda1d9c6bfca91183935e63c688c29adf13846b3c48b0a8128ee09d818313fa275c52f89f913c228ec27d8d4504e2085c364869b15f6272c547848b15e60ca41708c1c9a87188c5dc478d93721e345da829b07fe02a467ac68511991e364dc8ba706ce2ebc0558bab00d61e345d68285175202a424486850f461e0467a8bc109c234b455e89d913fe359c2b18d429acf2f0c5dd8cfb1ace22a41f688cc9acf22246b28bb299f71fac2de4cf59786259c5d78ba9091202a45d38bab0d7235bc35c806b0052188c4668bb907da03c46ae8bb28f1b2e9c5dd80ab175601ac12a813b17ca322c5e0878d0f4619fc5dc80f112bb122c6a4478d8d3a1e344c4895d0521322e270848b15e50f8e1f18bb29373066434588cc8caf26e4003457799160eea1b3c67306ce066446643678ce602ac3d1877f0aee0d9c32b88c28aef0a7c1ff88cc86cf19cc3d1829b176a0d9c67a8d77118619442de4523821617846bc43678ce61e8c5d782930efa2f0c3bf8bad09fe2e9c33980ab175601ac1b3800f00b6148c5e08c35157a27644ff857719f6350e5dc80f1030933ee3398d7919eb192c4614577974e036c091866902f5148e27f896312ce1ae446f86e71192197424583ed106614fc5d985e9157a04e431189d901b627fc0bd436780d600bc01680290c462ee4078818513fe276455e8c351782258c1d284c51a850a4e005800d014d02ae14983671ace02ac3398c111b01093e5d9852319e902ae055824f0aee33ec35f45779776359c1b380ab023e2ee401480db05261a842bb87b50f9e35fc13f8bad174e04ec462885f176e01ac1cf834b052a0a3c6a8817d176a02a45e189f917ca2c244f08bb314f60eea6bfc3fd1b01359e1b380ab19f61a7434287a304fe093c35f85691ace1e3414888c29acf1b9c4614ce18a76331e627817c86cf0a3c1b348cb93ba280a1b3c9a1178626b45da88cb015600a4007805b00b2047c06d8d7f05262e9c0358ba91b0e331c3428ce1177636143bf8bad09fe14fc55e89d913fe05ec09c8bb307da22541ef865d06ce17a2670c293174e26b45da8d871342359c5e14cc79afe0a4c5d389a11786232c0558029001e016c08f8bb901b633ec350806b176e02a413f824f0f361e845d686bf1b0a35ec2bb8bbb10be1ed46a84cb59112223c670839e815702ac3d08cb48a5314a45d94cb5996a331c14a8bb4998f))) (q (ReplayFast.packedGroup 6 0x1e5c5de478b8f1e0954312878a8f0b2eb43c28bba8f132eec5e18789175926164c28bc28f371e6c5de4781977a2f0c3c08bac93672ef468e8bac8ef72eb43bd8bbc8f471e8c5de49b197662e9c5ef8bb0918f231c5df48c5918a2efa4cac93d0a6a25a445589b0914324f44b485350f1e26ca1facbb3176a0fd45df43ef87de2ed2144cbb5175a0a245de4403976a2efc2018bae880f2efc5d3840717690a765d38bbd053a2ed244dc89b11421eca089cba702262ec24c7cb7516e5119e4ca8467131d34de42788510e9b2f043a68bb89a1f06140c0807d02720fbe5d783ef176533ee03f818499e324bc44b8994932f265c3c1869e932f19844cb86db0d3d322621781b4990304ec0c04af9827a348a518cc890c79280647888ef13b7164434d8d6115990be60f182f9092a11ba4e9c8d311a2354a4e5c12d1901271603e80ef09d205ec4e28a010652276c53149c7848e08145188b8f1435271603e817b13f6274c51882490496085c10a81a303421a6c57c8afb138e272c4e28a8f000e0b9c20b4c8b89d2349a640c0dd042605ec06189f9173627aa5c6c2e505c6272232dc5e10cb527764ee8a848b7f185c0888105001e02242ce85be955713fc548c13b0ee209c252dc5950cb5288e45b89e1830227665ab89d7963628024b5c249048e03a406e81a117e12586464891b090e1bdc34248e792aa255c466c9231242232646988d50d09230e0628d3691231cf434f477f8492091427381a30d0b2a4420b46238e5a1e4a2dec41f097a0da41a5854d068e021c6c58095174e2edc2de8bbd135a0a244d28bbf175a2f0c40681390a1a21bc45b81b1077516f637d8ba88b530d8c28983dc8a470154067800e894b01ac1a344a3868e0d0401682dc89330e3c1c9834d06a20ab41588cf2892718642db865c87db122c29f43df99a2061204dc4930931024e049879d01350e9e014812287430b1c221439d9a962eca1cdc4a50832128a14cc9dd14450a4e10a821317e102a60eb8d4e813702a45d4809b1b110a1e57c869a841b32d44aa40a98152061e14c8ba6815710dc16d40a9815602a44d088cc815301ac049873d1772026c3a08bab01e206144ff89d9157a05dc34e8c2b17822f0c0c38bad014e2ed44d6829b182202a20c3c06b030a27fc4ec8abd05122ed469682851a1d02ae03583ff176a10045d383ed1766024c3a08bab0d3a30ac5e0809b07fa02a45d78285175a13ec09c8c8a814f13fc61a409b81261ad46b680930e7a2ee43a08bab014e2e9c078869d18562f0435a86b70e32026c5dd879f119a230c1ff8bb509c20fb45d988910dce2f0c2de87d109fa19543238395073600b461a800f157203644e982111462092204dc0930e7a2ee43a08bab014e2e9c078869d18562f0435a86250156061c5da83ff0135061e03584e1030a27fc4ec8abd0a82122c24680a08157029c5d380930e7a2ee43a08bab01e21a746158bc10d6a01ac4d689a1176a2f0c2708d7117660fb405540a181422ea2055c6250d3a3642053c09308021e7c466409b919233ec2d585bc81271a840558bab041a26b44d389a1176a2f045e184e101362ebc24580931776029c3458401050e0a645d68ba90ee213fc29d8ab913a62e3437f8bb7030e0a4c5dc873903190a4e2b18960830f2ebc24584e1030d06364298d74830f335442f88c6814f061c049820d135a2ed404d8baf091602ac5d589a7178213840358ba7073a15045dc8abd0cfe27644ff80a701b60612053cba7177601ac311861f005e158c14980a70bd60164688882f106e2ecc1f683de830f08344d68bb501362ebc24580ab1756269c5e084e100d604ac0c6867f030e320c5d3418780aa061c4b0861f005e0344007418d841a26b45da809b175e122c0558bab134e2f04270806b17720e740c68ba6873b03c40e3cc810309024e03580ab175608344d68bb513422f0c4d38bc109c2026c5d7848b012604ac33981c700aa003c01780290c462ee41d3840107da2e9c5d980f102f613f4555409381262ecc44a839d0ce6231a049c39d038e08344d68bb501362ebc24580ab1756269c5e084e113422f0c27e8539157a27644ff83a11772148c0498ba701e219cc035817b02722eb43bf8d8500b6003c1d3c02d074d024e339869d0f36361402d800f01263652291c3a1041a26b45da809b175e122c0558bab134e2f0427089a1178613f41ce81c70ce61a84014800f00b636143a88cf1118d0f8646786be874308344d68bb501362ebc24580ab1756269c5e084e113422f0c27e85391576275c52f839d038e19cc0358cff00b60e8406d8117135a2ed45d7848b134e2f0427089a1178613f429c8abd13b227fc339806b174e05ec09c8bad050a02a42b185bc8743188c2b18bb710260cac15583a6873b071c339820d135a2ed404d8baf091602ac5d589a7178213844d08bc308020fb445e8ba7176613f429d8abd13b227fc1ce8bb919fe016c342439d80d617b4078817b02722eb43bf8d850cbe016c2f4800f106e00b401483a4838f08344d68bb501362ebc24580ab1756269c5e084e113422f0c035800b001a148c5dc839d176613f429c8abd13b227fc1d081c708022e9c05180f1050a05ec09c8bac874304ac0a883e1174d071e10689ad1342026c291839d176619cc5d780ab175601ac1d088c7041a26b45da809b175e) (q (ReplayFast.packedGroup 6 0x2ef45f08bac8417082c5d4420984122ea20c8c191174d06260c48ba6851f2eac5d4828f1779061e5de8187175126de6578bbc832f065c5d3479d8f3a2ef24c0c9811785260e4c18bc2917722ec5df495b92b62f024bfc97f178526765e18bbd133a2f024cfcbb51786267c5e0499b977e2f0c4cd8bc093532efc5e089a91769268e5df8bc313462ed24d0cbbf178626845de49a7977e2ef44d38bc08f431e845de49ab976a2f044d58bbc8a9315245da49ad976a2ef44d68bbe934b2ed45de89a51785152e2a58bb491ff25a447f48e5927a239229ac93d115614d43c789b685bb0ddc16e412986ee08cc0bb85ed0251048e11985ed02ee048a480cbb318362e9a207c377062605dc4558535081d049611983770bda05dc09242a584661e3c12a81770a6a0a92153c1f90f1e14d40bb8255054d0a86119878f03f209540bb82a0855308cc3c7817703f214d415448a58c4a22ac4b488a48b5718942d545a78c4a16b42d348a792d224021d4c3a9115618944534c0d978630345d9465d8cba2eea1eec3dd1765167e5db859f17712f1e2f68bc7177524e649e8938979718945e548a9875218944b488a8927725a449d499993322f0a614cbc317662eec6148bbc845f08cc117422d8466095411642a38f1e08cc0fc853504aa0a8a611cbc11786308c5d9425384a62eaa1b9c37706e50dae1b58bb0944b28945d843d387a62eca1e3c3c717650e561ca8bb087a30f445d943c387862eca1e2c3c517650db61b68bb086cb2ec41b28bb286df0dbc5d9437186e22eca1b4c36917610dd61d4837492cb25945e0495f92be2f021ecc3d917650f5e1eb8bb2879b0f345d943cf879e2eca1e5c3cb17650cbe1978bae86630cc45d74337866e2eba1e0c3c117650bee5d982fb175d0c3e189830e865b0cb45d743c987922eca183c30717650c0e1818bae86230ea4188430186022eba17fc2ff175d0c161828bb2861b0ea4189830c866b0cd45d7433386662eba185c31307520c2a184c3a906260c220fbc25503ed07ce0fc825503e507d60fc81f483e307e412a81f0839707e411981ca8a572f0c2958bb291d324f447444a183f214d4250449f862614d424f436397660d8c5d84525978614945d945338a6a25a412a853287ab0f545d945139766144c5da4517976a145c5d9427584ea2eb22a3c547176915162a28bb48a87150c5da4531875214d412a85308a5f2f0c5d6852f176514a62948bac8a4f2f0c2938bac8a432ed45d685211785147e5da851f178514765da8bad0a3a2eca28ccbb50a322eb214fc2330a6a07e40bb829e8cb319645dd46618cc22eea331c663177530c65de8bc3174e2ecc6188bba8ae715cc5dc4565977215945db4bd797722eec5eb8bb68adf15bc5dc45b58b6a2eda2b1cbb90ac62eda2b8c5711771184e3098bb88ad715ac5db45679772159c5db45698ad22eda2b6c56d176d15d62f685ad0ae916ee2dd8bb6935f24f43c78969115626ba4dac8ab0f1e25a429a89b498332e9c60c8bb286930d245d7420f841e2ea22e1c5c3176d17062e08bb68b8f171c5db45c58b8a2eda5e4cbc917610e7e1cf8bb0874b0e945d8496792ce2f024b1c96317810e8e1d18bb08a9b15345da46918f1e05dc31288ab0b5a1a42346c78f02ee17b42d686250d191a4e3c788ab0b5a17b40bb86928b6f16dc5db408f976e023c5d7409f976e2e9c04f8bae867b0cf45d74097976e025c5d4409d976e2e9c04e8ba8985b31145d34099976e02645d7419383262e9a19dc33b175d02860508bb6833306645d340a3862607e40bb80a2814b05dc0fc85ad01490b6e18982da85b30c4c1bb82d887370c4c29a81f90735182e3058bb88c1b18345dc46098c122ee22f2c5e51775178e2f18bb88c8319045dd45e98bda17a2615c625185a2eca2f5c6250bd5179e31285ed0bcd17865dc85e1177518163028bb8824f0ddc11985ed024d0486119837702ee04820b6c62502ee09540b6416b875209540bb816a82df0ea4312817702dd05c61d4825502ee18940b8427784ee2eb232fc65f177515ee2f6857a839f08cc0e741cd83f207320e4c23303f207222bcc5ad0af107be0f78bac83cb2eb40f28ba8872f0e5c5d84119976204645d5411382262eaa08bcbb9174e045c5d843fb97622ebc1fd8ba687cf2ecc5d883e7175d0ffe5d88bb507fe2efa1f4cbb1176a0fa45d9411d976204745dc410f974e043c5d843eb97622e9c1f58bb282eb0ea4312825502e905ce1d482550c4a05dc0b9440b875222ac29a817706ee102a204c3a90a6a0c4c0bb8377081110361d4831302ee22ac29a840c8337066c5d3411b9772046c5d5466b97722e9c3358bba8ccf2ee45de86671775042e5dc810b176104165dc8105174d04465dc8111174d19f65db8ba70cfa2ee2340cbb9177a1a045d3467b977e2edc33d8bb88cff2ee45df867f17791a0e5df8ba70d062ee2308c6111771181e3038bb88e9b1d345d5460f8c1e2ee230bc61717711cfe5de873f17811d1e5d58bc10e8e2ef25efcbc118562ef23a5cbb90e962eaa3a4cbb90e922f0239ecbb90e7a2ef23cac7951779185630a8bb884a309445d5474397722ef43a18bc08e9f1e3c49e82330e9d1d165dc8bab0e8a2ef23cfc79f17791e0e5e1878317751dde5dd877717791de65e1877917791e1e5e1878717591e663cc8bbc8f2f) (ReplayFast.packedGroup 6 0x2a3460e4575883610ec21b839f1a4e03245df8419144a2f0c67683430052296c007805b00aa33c44af8965134e240c3e886b50aea185a481cc990f66231c3fa861512061b6434685e90cc533c620d893a99db0bf417d87b3001e00cc3e84bc3821e021c5e0c00f05f60d0a5dfc99b12be24bc1ba8b08977b23bc4b94bbb9276257a5dcc0ad001d2a265c08a89082d2ede0ef8d57082d2ed616783489767180c2ff85531a692ec64cd8b08975f08cc3564bad88821af40e6489b9776226c5d9446788ce2f0a5d5cd3717552ea66878bb4974f2eec5e08cf11785265e5e1899717750be65d48baf17660be45d6465b9772196c5dd45bf974e2ee42df8bb686270c4c6ad40ab862602aa049cbbf1762024c5de4ceb977e361c5de4c99977e32645d94a5b976e362c5d746e7975635a45de45ed9776296c5db449397722eec67f8bbe874f2edc5dc8493177508ce5dd86e7177d05de11981770bda0e9a2d6cbbb0bda36120fcc1f902ee16b46bc429197860a445df424f849e2eb21d0cbaf07422ec22d4cbb3176a16a45d8439d873a2ec2252c4a5175d30465df8baf18222ec2671cbbf17622ebc5dd8d4d1779336e5d88ceb175d333e5d68bbd1a662f0a2decbaf176216f45da44a3976e34345d4437786ee128c5d7409b9752026c5da4095975202545d74891977222445de4cb997822ef46908bc299632ec45d98bbf19da2eba657cbb11766338c5d7466997722ec43348bbe97cb2f945df4bd597762f545dc4ca1977234045df4087974e021c5d74c5d97762efc6678bb898032eec5d78ba718022eca584cbbf17662f0c5848bae988b2ec45d78bad19f22eca61bcbb91a2a2f02048cba701222eb2110cbc317762efc5d382211761304e5df8bc319422eea28dcbb517862f045d7851b1761264e5dc8c37176d14565da8515178524f65e1893d13262ef25f5cbc3176632c45df421f977e2f0410f8bb493172efc6098bb0913b22745dd489f9786227c5d9488b977e222c5e1488f977e223c5d948979776225c5e14899976622645e1498997d62efa443cbbb110e2efa442cbc3110a2efa49ac935178524ce4998bc0930f26245e1497d93162f0a497cbc1125e2f0a0e1c1c3175525a64c38bc291f323e45e148fb91f62f0a4acc97d178509361268baa91bf237c5e048e191c22f0249bc9591781081e1038ba887b70f6c5d948fd91fa2f0a0f6c1ed1759238e4718bc084ab24f44b489368463095411841b9975206e45d541bd975206f45d541bb975606ec5d441c183822ea20dfc1bf175107ae0f58ba883c72ea40f18bac892b2ebc24a8ba88cab19545dd46518ca22eea321c6431775166e2cd8bb68b2f2edc2cb8bba8b4316845dd48a397762ecc4518bc2931b2f0c4c68bb292632f0c4988bc08a5b2f0c2968bac893b2ea45da849d175d126e5d4849b175d2f8e5db8be317710b5e16b8bb085972ec41658bae85a30b445d742d585aa2ec2167c2cf175d0b4e1698bb086730ce45d7434186822eba1a1c343175d0cfe19f8bae858f2ebc1638bb085932ec41648bae868f0d1c5d742cd859a2eba248cbb509222eba24bcbaf092e2ed261ecba9187a2e9a607cbbf181e2e9a30ec61d177118863108bb883cf079c5d4459d8b3a2eda0f4c1e9175116962d28bba81132edc0448ba6811b2edc0468ba881172ea40458bae845308a45d5422b84562eb2113cbab044e2eb2324c6491775194e3298bba829f2ecc0a78ba682ab2ecc0aa8ba682af2eec0ab8ba682a32eec0a88ba682cf2eec0b38bb282c32ecc0b08bba829b2e9c0a68bac82bb2ecc0ae8bac82c72ecc0b18bac82cb2eec0b28bac82bf2eb40af8bba84e709cc5d64159975a2ecc0ac8ba68e832ef43a08baa920725a4481477d977a2f0c3be8bba8b2b2eec2ca8bb68bbf2eec2ef8bb88c8f191c5dd46458c8a2eea325c64b177519363268bba8c9f193c5dd4bd397762f4c5db4bd197762f445dc4599976e16645dd45a38b462eea0adcbbb1766056c5d3488d977622345df4c2598ba2f0a44acbbb177e22545d9416997762ecc0b48bac91272f0c5d98893177d063e0c78ba687e32ecc5d783f1174d10065d88ba708022efa1fccbb1176a0fe45d74c1b976234e45d943f397662efc1f98bae880b2efc5d78405174d22f645e8bbe87ef2ecc5df83f7174d0ff65d88bbf07fa2eba30fc61f1771186630c8bb88c37186c5dc4bcd976e2e9c5e68bb8980b2ee45de8c05176d23065de8bc3174e30945dd411f97562ee408f8bb0822b2eac5dc8115174d0e661cc8bb0820f2ec40838baa82072ec40818ba6821b2eac0868ba68317062c5d34195832a2e9a080cbab02022e9a084cbb902122eaa45fc8bf177d19c65db8ba70ce22eea336cbbd177619b45db45b98b722eda332cbb9176e19945dd467997722ef433c8bb68d0f2ef45db8687174d22ae5de8cb9177d19be5df8bb70cde2eea3c7cbbf19b62ee2339cbbf177a19cc5dd468b977e2ef43458ba68ceb2ef45dd8675174d1a265df8689174d19de5df8ba70cee2eea347c8c1177d18963c781770bda1894455868e84fb2ed45d6827d17550a0e5da8bad05062ea2142cbad17520a145de428185022eb213fcbad175609fc5de427997562eb413c8ba8852b2eac5da829517790a365d58ba9051a2ed214bcba717520a5c5da429b97522ed414d8bbc97c3)))) (q (q (ReplayFast.packedGroup 6 0x1272248c72d0e62047a181c1f90e3220c4248872d0e62047c34688bb0c3e035c1ba854906051a36248872d1a722882248c7191352087c4b389631bca002c06480d70922349c39782cb1ba507e63468ddd0e321cb43988c33023e349c16381f89be708c41294ddd8d1a1cb43988cf7823e0e8a346c9a9118907ce1cf82cb04fa20b410f8cf703e512466f280d3020e094c5d6828c83e70e7c1d182cb020e377c3d982330fd61a3452d834700d2124424e8ddd03e537c651282fb06c60f4424b8341058e0b2c20f8dbf0f6537be21f87cd05b9145e2898517083d37b624b854c9bd7296c1a14de98a3e0f8a6f3c1c507c612f41b94de5906a13141ba4de3944a0e8a6f0cde1059237640074de19a4e377e0838119001d377634e88ea9bb70bec24b83469bb3041c6e44c33823230ca6ebc3dd07b632641658c2f0686230e02a88c286ef0ddc3e683409bab03141ed4ab3956a2aca6e9c6210cf6374635c85788a3315341a384c10116107c15085189b9f125c28b854c99b70bec64c87b319b6015403083471b1f118c3fa4cdb838a336c6c783990681373651287b29b97042c6e4c3650745371e08e8c3286271f341894dc585b610f4129823104f935ae6b581de9b1f349c1d182c705920b2c1b18a2506ca107c00787b318ce0d1c291805b1b1d370e5e78c9891ff1b8434f43038836047c69383a3059212f4261854d04a622ec14681cd0d76350a0fcc2cb1b860c0c20f85bd118e231433d81f9134516f617f8301001e0db43d941f9868e07e41ba800f0f6220dc02b86210af21a7447f854708dd07e60fc828c860710741b4836b001e1ecc18185bc9b8715244624dc1868e0d04016852387ba148c1f14dbf8fd20d1c02b846e9b7b04ec31d4dbb837a083a6dcc08112b936de29783e49b6b00543548ca49b6701f44078db1830a33264ec88b6983b332460e4daf961e2932543c417150e23726d6c5990b8936ae42987c312ad36a62cc865c9b4f35844b24da5984a19826d1c60d0b81368649089549b3f1e243304d9d8f12197a6cdc4fd0a793646065865e8b4b16943d94d89957235626aecb8f14e13566246854099e30d3c5c64c8d97c2280e37e82808b77266c51041c98d7607222bac6f90b8d10e637f8186874332341f640638aea16ec4d38063117635343f684190dfa043424d806706920c441678c9884eb238416782738aca1f42031c5bb134e018c6ca41018236003a031c8c7020216ec4d383a1133610e40358d4d08321be437e866f09360d2421e82c7059e0b3410780f30f66018c6c88311001e09d4139837119dd10e62dd8101134e266c2ba843901e6061437c86fd13fe19bc24d8b550ebe362458b87930e5e09e221cc575020216ec4cd82c708720d222bac5bb111e269a21ccd2908e235742ba43a1820216ec4d3899b19e2366c21c82fd1a9a35dc03588c712ca0e8438c84ed09fe0f8c09581690ebe334a21ccd9b19e21ec421c88c692d301ac6ac80a0887316ec4cd84fd0202269c1d082df12d210e407986f90cde2b0409e8ac314060602560cba5163a2bc4337875f10fe04f43c9863d12f61c9c38d8045140125a62dd899b09fa04044d3843901e61be40c2866f13f221fc09e8b9b14f60ef221cc41b12d10e862dd8101134e266c21c8d4d1aee01ac4b2871907422b0c58e87930df21d7c33743a19582280c29f818508e203cc1d04d9b8b76269c6cac8c71a731be433d4cf18f6216ec678899a930f27745d24969858e353c1cf80c906e9223e37c86118dfa02822ddcd95111e28840808419161223146128291111634e447082cf0fa2257c30886b5130e25a4346869f0b7616d46a686e100c60c426cac88f1a721e745104d3992ce23846ab488f911e34e451084fd083636541638d4f073e2314064883106e93656080867f01e636544ff8b55157a14f46ccc53f09ba12341474d958ce6361609e8180911f36546c2888f1189361620d8d850f6536564c488c49b2304ec6c48d8b990a06026c4ca41157a13fc555853d03a213740dd820e9aeb0b1c6ba4d399a72106c4628233110e36126c3c66f144134e63af86f91a7227fc5aa8b170dfa1e4c050849b0e320d2421f89669a73040420d8a21118a19ec69c80f3030204f464c89891b0b23845dd4d3988360b1c6a7839f1a72032441883750ae935e642f88c49aef10ec21f83408203040461e86ff013d35a626e8540820335346b48c0f134e040437c809e821b1be42e241019ad2231c08089a708321fb41888009001a017c033810d1adb1bf40a9410d9ad2066c4d3810d087e0b1c16781270f6620b44b286170df21702086c9a706921bf424d4101934e35a417d88c71ada0f6464c819b059e04041a482a309350406080810d001d35d6512839e9ae3177c32f4d6d85021bf44d34d698d121be43454cf590fe33d26b0c43b087e0cfa6adc4fb0a79355e14888c49a9f0b1c6934c5798ae15026a6c343086e0d1a21cc439087a0d026a5c9a7144134e61638d211a4e34de064839e9a670b1c1a44d2194b60d2268ec6891441345664c88c69a1f22544634d0d8b3219825a0c7190e5e269c4b34b238f562d045b38b229a0323bc4bd4cff933632ce44988c496b723740038cb316b52ece3018551176533e641e88af104217fa5dfc82b169e2e3c59c4b73946a2b8e5aa8ae2951b2dcc5ba8b9e9207) (q (ReplayFast.packedGroup 6 0x10d654c843493bf2a4c21a49d5952e10d24e8ca950869105e5458416818727b406149bd93d6030a029c9e500a518564f1805284a3277c029402793a2009a0cbc9d5004d001e4de800682e70ff46a782c7073e032420d83750f62106403189a9144237944b18615092e065c1288123001205dc188833e82e305cc0068170982f143460b4cdb801a336a6c6c8531b19146e4cf851a9817004c6054dd78ec2398a539c85514e50e9e33283a69b7f0fcc6eb4301860236fa57cc87f15f12f0e1f88bc2988b21c46224c199832056272fc3ef1cbd386605d8e189c670f9c7194d7587ce35d22dfc6150b7d10e637c843886ef35dc1bb4dcf883a373a6dacc1b1bb12d0639c8b40844319dc1104d4582723512373c75f0dcd30562808c14984f10a46134529840236d217cc52905f116a61f485a89d1b306c5104e8b87e62882607c99b181d087e1ff821e93630fac4d84c89804232220e4c03703913a26251859e9d0f058c0074101821204023a5c74b0d3d3a160af800e9d07178432e4e818a9e15d273fc2e1065138463bc88f91c2139f656c85da9cf7158c34f4e7980aa05aa73bc05502d6002c0514e1d89a238721b9c3e3019e0dca73ac1d70eba09c2739c2dd068539c60e882709cdf01ac0be49c1800e27045c14e6d80f60abc5384e6b849209bc64b8a2e9b1b154c0c68d8d0c052e665cd8b989cd3067c1254d198bfe34643014e6791a632925cccb9912f5271624786eb1389396609d87611cb139962ed81df15b228465b38a109cc703bc3988cd1190139861ee80cf02d9397e24e80a105fa0d1a72ec161001d396e04582fb068d39663968e578f26321e643818094e72344158880907261f245398b751659261e1a8891f10ea25e44c383ba9cab159c2e04e53891e0ca24dfc7ab0b2226fc5904e518b220bd4727cad1161e2962726c2e505c233ca725c57d0b81392628f83dc958f2d245634e479a4a1262722c5c1068635342b382dc9c3304ec0998e190bb9390e03e81849a2f23b468b4e41923a2552087c10f001d38fe58786f315f72bec34d4e3d8efa198271dc5ff0b9e17344e44e3986c6026a45dc7930ec222ea71bc8d30abd38d624e83469b5f26cc0b286609317262c03f88aa941736bc50544a580fa1292719c49705fa16a252fc7c714bd38c65f489fa945708941b08a2b161e29aa717c07d02f538b65738a79958629e2715c38f1c5335744fd4e278ede09c2712c2e5065129c6538839294f72e6c53d8cf199e20eea711c77b0d3d38862e585cf18f1387e389870b04d5134e2698e1d869a0e3a272c2ad09c92a3e54784169c3722242e3805b0b5538664e68ade9c2f33447094e158b2a2222709c0f3030938465f68cfd098224e2707c67b1c1929c61958a71171e2972654cb7d1951195e5be86569c1b158c4444e0b8bba31c634d8c7115b138265bd8a049c0f04e40c04e0586a21772678c3bd06a233c26ffc15f0cbd2a160e7820e93ff22244ff85c494bf1ee419549ff805e15ea4aec7630a1a04e413741f38df207ca37dc32b0c9f2aec248cb7514bd0c0e4fc818083e712444ff81f30e322a1406d80c91bca258c4b2899b09fa0bfc337864f118e1cbc18186fb0f961704035895d14b52a1624889ff0e322a14397867b0c3e350c2b2883701ae158c6f2837508362b064758964950b12444ff87191a4e2a144b189671bca13143e6843f0016034c20f82db04a616f435e81cd0412082c1a34a85892227fc1a581f3133613f46ff866f0cf604f443f83bb03b62a145618ac09bff07cc248899b09fa349c4ff834b0e32231c42f88311c0a01ac0ed813d1bfe08ca702c8c71c0720c4700cdf51a4d37fe3e68965098a24ea6fac5c50b8e1fac3e787b28df7036c6ef82ff0b311246248872d0e321bec6e9c78f1a86231c6fe82328df737d424887310e5a27fc38c8dd30f5e0dac1b688370c42349c01c85790d76094c11886fb04f1374e248872d13fe1c646e98df90c4237f63e78d269bf3035c2f54dd39bea1244398872d13fe1c646938df91ba617ac3104dfb810234426fccd271ba600e41ba857909861aec1294df78f9e15e26fac4910e5a07cc38c867b1a862884463856511420a42327ca21133613f41a588c710be20c411985651a86186408e80c90c9e191c325800f06ea170425e84c3011e015c13b83ed027215da540cb551501377631d85c90c3d09ce16582729b730aac6174d578bbe20e24ffc1f30e320e7c1d1803101b612444ff831312ce266c17f84fd1aae231c11987cf12ba36e46e2c06b0b8d355e6dc866e93ff0e8c1cf82cb0922036c0f9868d060607cc24882cb0d1a036c46382ff11771be4337468d9336355a28cc1e3041d0bfe27e813d10fe0bfa181c4fd10be08cc09e82ff8ebe06044ff8b5517422af40fcc97b122214fa0f9c719117626a44b38303073e0e8c018831303f21a341cf87191352259c1d180310626258c21f841f092e153417f84650e5e0d1c46181f285ff125c20f89a9023e042c00782ff0a310c0e38c88bb1352258c4b383031bca002c06483131a4d22ee38c872d0e6212441d18d27060622ec6e983750f5e20dc31080391b89374e00580d701a6187c31082530cf61f3c35d85789177106c261836b06d2094c1468035039a0b6c2b78d430c4217ac3c7468d86061c641d184911352258c260854d0dfa) (ReplayFast.packedGroup 6 0x1a0c5978df9054602747918f25118e380c1d14f2590fe052428687631e062adc64b8c6b1896344c13883bb077a348c67a897b0e2a1b54026835108aa24ac0ef8e75942e2e226fcc1530d062cbc792874d0c3e172421c8f051cea0e8c41b8df89ceb123443f81490a1a1d8c29f8ab7192e31ac6608c4b1a2609c473a83bb077a348c31f8cf51a021c54026834f1e6b088c2c88acf14512cbe21c8f050d062cbc51088a11d621d342ca82a3013a066c2e0856702ad3cce0a08f31842609ba551c855154536863928da09e5f0d3c071838e9e5b234c39b89569e572b245af4f298426308240cc819071d3c9e63e8f109e4b1a0c7828f2391422882790c5eb0c313c7e61287891a193c7615783929e1713ec7858f1b86a221dc1dd4e739a9a39ca78ccedd185d3c5e30e85eb1e2b035c1d14f1389f609bc1388217042608541438a6906be311c1da82e11ad52db627884f719962db447b4f1189f60fb2787c4df09ba1d32782c6831e0a28844d086fd013a231c2ba8f0d8aca0a42785c4df1ace2adc6358c971572312427d826f042e08541438a95170624b44aa895310aa232459282e110fa0ef2784cc25118d3c1e40f89549e0b3c143418a209e0b1be44d04f0389ba356a780c2af06553bfe42788b49ddf15bc7774efd8ef21a7a77dc13b01b6047c64089f9192e31ac660826f077636f405f8217042a20a41af85db1df32b745354bbd97ea3bdc5fd892117793bde4e68adf0bb51626582858916053bd628f8c0d19dd3bce28f8c0d07c53bc62b18eef8d3e3bb63bc87a29dd7203c5ee4ee987c62c6c1ed4ee780be01742374ee58b8a3b8e007859d0d3d3b8603f85c49d4b01547524edf87b633bc3f688a49dbb20dc2f54edb901a01fc6d84ed990d621945fd4ed79262258a76ac99f0a3e1532769c72b0e3e1a6a768c6650aca1862767c49d1cb50e9e25180cb074d3b360b3808d1d971994764c59916853b1e004800d02413b160888105001d3b0e0b382fb07c53b0624c8ebf94f22d6244bc89d112e1eca75ec6651112171430688c3074d3aee1378271042608540ea8bf0965f19ac6a180570ace055c5974eb9892229fa54fc84b05622a7a0abc15702a2003a621c793188622da75bc66716fa1e8a75ac883160a2d12759c7630f252ce6333861f0bc2015c5be8a5b16722e0259dc6650cb219842f08a5b16753ac6332869f1d5f1d245b34ead850e1a6c6518a17025a084c0c089f9192e09bc135850b03bd3aae41f8ea990ca22d2753c1850306037c075813319453a96017800e9d4730b40074ea182723a7e45b8e9d93b2060a74dc6470b2a347a74cc2170ed224841228e9794722a62325c7770c96347a74ac8c912c22bec5bc8a8f090e139c0d08434953f22c454f8b509d27191c6d14e3181d2067c0bd8e310495015e30f80571d1d3a4627483a29d1f187c10e85e10b3d015e3258647105e350c5ea85650ac6015c3d9869f1cc71fa43704dcf9b9e398c59c86590b2a224430f8619018a00ce019800e9673398c3248b389cc701842e24dcf8eee19346e74e118ac618624f6c50513d937de5a185990b2a373c0658df19326003a6e7c8911a3f39ec30c4cdb8946032c32f8795074d27b610a89ec978723444a749ed89aa248c4f64b9b95f60a1c5fd82b519452e3e12b820497032df4330865f0b3216542f0800f11222dfe2b38d4296fb1ddc4488b758d3e2d9e2b18d4296cb159c30e86490b812d5630685c69693042c08e800e9687368c32e4b3d807237da59dc6490c9a36b459ccbd70b812cde59886490b892cd62b285c09667158c2e04b2187c633bc1838b211a4d2cc630e861f0ac61d3a597c19b185a022400785e10c3a16dc32e41c18cc2016c2d18065041e070434f4b2d82ce0f8c033866096571cc442780ef09d206144fd89d718922d5c4ab891311712ca630f865f0cba1b5c3a54b2186c6372c51287b305ae0b54007841f02ce0c141f14b1f87fa336a28dc3f90a352c6e1f48df096331ec47084b0f82062f0a55ac3ef1b9d27d655a89f493d32ad44f44a0d956a2832527cab5149d29b655a8a6c942f2ad450b4afb961e2bea586cb0f16192b765878adc95a32c3c5684ac9961e2b224f9cb0f13e528565878a14960f2d245a14adb96922b6a567cb49159d292e5a48a4a94d32d245344a579692295a582cb671a3d2a565b38a94882f2d9c20b4b0396ce2c6257ecb6716c929265b38a4894ab2d9c52a4a9d97022a72549cb811525001e5c0800695872e045bf4a9b96fa2a6a528cb7d14a112ee56184ba886b2b0c21a40c39586030a51ccac31471014e58d805295cb2c6c5724aef96362bba51bcb1b146d2bd65aa8af495472d545514aa796ea2a9a54fcb75153d27965ba89e493a32dd44e8461596ea18520cbcb75032d20ae5c7882a8f932e3c3e44717971e1c5a545cb8f1515277e5c789de804f2e3c0134a9797362a5a4f1cb9b13c526f65cd89bc84a32e6c128482b967220aa57bcb3d10552bd659d882a8fcf2cdc3f34aa7966a1f9a3e4cb2b0f912a9659887c895472cbc3e44aa196661f2254fcb2d0f911eae59487aa953b2c843d54a9b963e1eaa38bcb050e2d2a665838716952f2c0c38b469b95fa1a6a54acaf70d352a4e57a869a89772a9c25d4a8b954612ea4f6caa50975116e550845a93d72a7c22d49e5953a116a4f1ca9b08b5))) (q (ReplayFast.packedGroup 6 0x1fac3f688a110fe04f43af8793163a2c5c5228aed0c76172480b811f1a4e18742b385490156334c252828c8a930e8c6a78549068e296c1b4841f0a8e09f4237850d1ce1405e80b901b80d6043280ccad30b21405e3af887f027a1e4c58b8aed0c76172458e88cb02fa036c5984a8b8a06248c5454e35814238d262ec5df0cf631745a485990cba405646185c0a02732140bd50118df2391433d88c70466159480882330aca19ec30e8b490b322222808c6471111403e43f8c6b1982312c31e863b137e2ef4172834f07714036286897aa0172c9465a8d0511e625da804c32b06520ac45c6500791aa254a802ca43174540064fc8c4b0dca1bbc65a900112ed400e6548a050369400648489529fff1b947fec6ef050d20664fc8819189624844bc4fe98eb61d543b184e90e6227ec4fc8be9189231ac12582491ff23fa443d896d164a254c46982869ff70abc1568bf09ff3234442a89569a2f0ef468b897a9fef04ac09c8f750cc13fd60c1857d1fa701ac2e24e458d061be433d8a21118e217c7e989a909fa3fcc3af813d1ede0bfc06d80ef0e9a3f9c30f806b0b9220bc31d88a915e21fac3f68c7d07da39127f9c67b0466159444485950c8e30dc7684fef877a3f6e5408a40903327ec4fc8d5d18961bbc40c4fd38df219ec51088a1118e217c3418fdb1fa61d7c09e8fe51fce01f47f74ff18f261b943944fef8ebe04f47f2828c9fdb27e4660863d0afa04327f3c1830dfa334c4fc8719198218f431d857d0b92043430f808d02013f4e37c867b118e08cc2b28dc50df219ec46382330f6a2884450885f0d063f9c0778fd302f627e46258feb0ec614343778d549fd71bf41414fe99a4a348c27487310eaa1d6c464895312de33c400181a918c13f4e37e8fd29fcf1bf47eac2330aca19ec7f08101194218742518fd49fc319ec0468f389fb71be433d8a2111421a0c7ed806b1fc204f43af8fe31fcb03bc3988e569fc71bf41464fe18df219ec46382331fbf15942e34fdd8b2a1a7a7edc6f90cf6288445088c70d063f6c37e80a1093a0d1c3f688a9105e04f43af8cd30e321cc4086861f00ce04027edc6f90cf6231c37e86f90466159433d8fd98142171a3c2c7850bd93f5e52d8fd58c8e17027e9c13905053f462b28ed11a863a4e7498fcf8bc2296a7e6c4ef0a793f2e1b183a29f93093c6574fc789f214fa7e2c12b0276093c1f14fc381d22fd27e0c9dd1c053efe4908da10f7a254a7dec4f3151d3eee0778fb989ba071a7dbc74d12cd3ed62f08de69f673cc42ed4fb18b02160c5fd82b106560c9c22482f69f5f283c0ef4fad84f62b7a7d5c78f1a1d3e9e27a8fa69f4b13cc7d24227844e03627d4c4f509de3e9e12587930d52109c36187530d093e962408a8e98e331c42ed4fa387320d0a1cec39d083d3e8650a81de9f3f001c5fa8a0f151e077c49188f112ed3e561d18d271f3a28941b182c705963e527cecdc71b96003a296c47709ea14fa293c5270a5a107a6edcdc71b960e8c00783631bb53e6e163833e9f3302d465b4f979bb2349c61983a30596003c51283631f2b2c7c20f4cb7996e03fa646cc8d03bd3e4e1958f91892227f27c7c92312a53e36007809505920d227c5cd051f1311dc7c3c4f70a7d3e162a0853d090611dc7c1c4f11a093e060c080ef04f13bde31e863710423bda7bfc7ad0d193df6040848b038d3dee6658ed28a1f35ac1358271042a143a76bced701353de61a88b249eef15cc0074f758f0a1a7a7b9c8d51246247c6794f719aba0e4a7b7c7af0f5a22a2394c7290e3a1a6a7b6c2fb02c60f8a7b5c53d0a8213cc27c84831a092ee629e854109e613e423884831a0a396c1a48ca305a22ee27b4c0df17e93d9e4198bd912c93d966828a4b058538ae09780df069e38ac0c04f638a7a150422384ef1ec3120c5474f5f800e294a733c95311aa399a7aec57f17ed3d6e42a8f2c9eb3178c0074f57918e0d247aac2cb04653d4e077828c9ea329d455e4f4f8bc222342cb865c903325e440c897a9e73166479c4f4d8e32350a7a4cc4b1aa9323652b8a1281eb03d473446838d063232782c1a30e56092a650c5e104662cbe2b2861c8d072cbc14e84390d06328478281051d8a02247a14f3b97f63c8e43c8d009e0b2cbc3418439194228843cf8f2299433c1427f84391942045408b8ec509ba3c0c01e8ab71576325c6358cc118963cec3b8814910fe09c4137897b1a020ef41dd8d230daa085c10983510c7a164450089bf159a2b4c46b8007142e0aec7a48f4b88aa077a7a4c48d03aa068c4e88a8899432cbc0c3868308722cbc4db8d4b09c23c1427f848d1e9214ec0358089013e30b455b8abb001e325c6258491015a1bac463885f19421dc40a4827104de33d44bd8d0103a6085c48f86f7121a2e6c1954ca18d062884044879f19413d263418439165e066c510879f1e8b350c30f89930ac603447724b2f965e3cda7a0c92312f12cbe21c8b2f1e8204147a28ec49e8f0b7c0e24f4581121a0c7a1c8c71312167a40ccd53104e20627a0cf050d0610e45978a2111423c8c3a682a3013a3cfe0cd8f3d93262402791c683179a3452597cf370d0610e45978115022e3c141518f3b1e463c9279dc6831d8a022408881570b322d0c79ccb3504652cbe5978f378dfa0a5a701c3a31bf30d2c1dd4b6596ca055a597cf050872) (q (ReplayFast.packedGroup 6 0x41044d384e10402411c03f8d651ba70b746e9504990260caa823c2dd208202ac10089ad0d063dac24689a109fa14fc55b8c6b0ef6380e09e887f1c051dee055867f00ae231a100c0ab135a269c27086831ed612344d084fd0a7e2af46428ab718d62ae45f482dd0cfe036c5a4877b208e04f443f83bd02f60b7c035807f00fa35341a385c509420194030845d04ee08441008242a08f02ac16e8b491ed61bfc33f85991ede36ba3bdc0ab135a1a0c7b5848d134213f429f8abd190a0b7433f89b30ef604f434f817b012601fc822c5630b8d410e003835515114106055879ea067247c816c81d12a940ae05588910cfe16544638f6f977208ca7b5c0ab050932562ca8bb98aca222216ec0ab05ba268481542dda05a02ac33f82dd118d15ce09d84ff075732540c042dd85ba1a0c2b990330156269c26f83ab0cfe3dac035807f00e201e47b78c9917722af4642904101de0a3a820c181207704ec1424f6f90be13f409e8f6f1b362adc55e8c6b190a0ef40c082df20760d0c01c8e729ed7217c16e86830ae640cc05589a709be19fc82080db01de037c07587450c3e1724821818313f232146608abd0c723dac2c18ca2a08704ec13f504181561a0c0e38d9719d62f94142503f85a20d222b9c0ab0cfe15cc4634fb5825604e44d9865e90570b7c1a1457385ba1a0c2b9807f00d640cc05589a709be22546cd8ab718d613f41d5879f051e2254119888d10be02ac3418fb50f9e0d0c16f882b077915ce81980ab134e137c44a8d9b156e31ac27e823310be0eac34182dd0cfe40fc06d80ef20761d143e785730c3e17840079041077a0b7c1a186ff0115410609c827ea07f40cc05589a709be22546cd8abd190a1a0c0bd813901560b7481ec6ff05093ed6055867f0d0618646a185e11d8e124c00782d11f630d0c1a4845f06212a2e0bd882b82720a121d5c0ab0cfe352c16e80ab10261a0c81980810916137c6b38abb09220cac15882af157a321456a8ab90cfe0eac6b281c70306409406d80ef20760e141bc81370e8a153c5fa861f0b661ba452c85c90de616043188fb1196a20aa1d5c2dd102640cc24584df1ace2aec2488ab718d60eac55c45d79f6a197a1d5c68305ba020419582b1055e0ca462484df015619fc7d588c709fa0b8c170885f19e204bc1d589cd20123fec56f8843123e20ac5458aa30bad40e648f89549b8b15f431c4aa392421c244aa48a99606327c20b42dd9b8a1a0c81980ab0cfe231c51089a1134e137c55182dd193215942e38a5b0f3e350c065861885bb217c27e8d9b027a3dbc55b8abd18d633046258c85077a0eec16f834f115205ec0358d4d0686264c16e48a9827a217c06d80ef01d61d1430f85c9105e22a43e986e712f618fc47980511ebf3d7c17a4aa3a06602ac33f8a21134e2684463885f1b8a1a0c5518c991312159481c503b81b603bc3a28d42a0731e7c81bcd431bef186406585ea9547137c6b38abd190a2aec2488ab718d6122c27e813d15f20ef41dd8d2505c60d3c7fd8df700d601dc18e85c719e2153c4688aa29bef05ec19580eb101233c26e7cdcf1bee2e0281ac7770d3d385670a88909b8b1a0c055867f118e40dc11985651f56371481a503781b603bc3a28056a06b02ac8169033134e137c4d084fd1b2e1a0a819c0ab0cfe26b4510503180fa0a6a817c50d0ee204f40bd89f913fa325c6358c4b09222a4457c83bd1a4a0eec4bd86d5009a0d3c7fd832b090a123c5db502d815640ae33f8a20a053359c55e8abf190a31546ca90279fe21d6478bc6ef1e2d36568128d9500de01dc4e6502581be04c40c04f179fe21d4c34d4d95830a060c06f80eb026e2732055c0ab1e2e224c6ca4d9f82d2367a811c1691b39408609581391b393c5e37c867b1e2e231a80fc77516172a545854f178dfa1a0c37c867b015628844d1899b184a22141488565203e3c5c0858e88a03f1bf426f8fd90b8e122c0358d10a03b3b345a4501788ca0c3a7dcc7191e1e315e62b879283f3036c26e81210a82071c0088abd157e01bc6428c5503021e4c098872b0e3e1b945f940ab8dfa1be405581f90cf6231c64c856514421a0c4d485c700d6128c050848b1b963ee46a18f0f0e9a03bc0e34fb981b63ee40844f0599de017c1ee41f983f202ac37e8f04a023002c00680a29e0b1be47828dcb09453c1637c867b118e3264738c5650ae939762b38e4582ce39722a4c48900fa071a0fcc6f90cf6231c0fc875f0df219ec0558c990aca15243c986fd0e3215d430c8d430196128a2a4c6f90cf602ac51088a103f2152464c85650d061d7c42f827d0fdb2c5c5768b1d119604ec6de85c90c3a036c3f6454983f21a0c37c867b0156288445088c70e6213a43af8793162631247fc80ef17d209241258b1118962c5c5768b1d119619ec42f8c990aca1fb409d828301ea3c140d08d55096615223f6c17d0c7a01ac7254549827604dc0988ca31452341411288f3124225ca0fccfab015702ac3418e4503e61be433d821f118e13f442f90110ebe1e4c58e8b1118fa312c0fc44a590fe04f43af84fd0f26334c58e8b1713ba31f44658aed077a0eec61a81810c7a01440598013196d02ae37c867b20221a0c3af8e4503e61e4c05588c710622c744658e4507461a0c09e80db030102ae8088e450df219ec4638f6f14421a0c0f988a90fd2) (ReplayFast.packedGroup 6 0x36c26e81f90a82071c0568abf00de01dc62a89cd0f261b947694d578156062c1fb83f5074e306c1f98d1f89be40a2249c4df198e359a1d3c18b01b60e9c05588bd0d1e0fcc1fb84931686336e37f828e968702ac1f9881307ee02041fa8c1b134e137c2458d2d15722aec55e8be909223214195832902f60abc02486f30dd240f43cacd7b025a2fca249cdcf118600a466d80a30b321e5475e43a78156062c60d88bd074e1be468f84930e9a3af2249c0ab0316306c1d383f70d1e1be468f88bd1d8e124c32e81611186395409044938156062c60d83a70d1e1be468f860f0c1a178424985c0874f02ac0c583f51836137c1fb83f30d1e22f406d8d67157a32147be83a71c5e05ec766806b02022d0c0b08ec89687036c055818b07ea0fcc1fb8c1b09be3df445e8d67157a32141d3817b00d61a3c73d8b42874f0e9c08080ab031622f437e8ecc874f1be4055818b18360fdc763812b07ea137c1f98d671576124424588a10d1e22f478f806b0052048405185e101923d3c1d3865f0c2e1d3c35b898513020f946ab82df0f660c8c15587d09e3f04ac055868f117a2d0c055868f1cf7165473d8574831702ac06d818b07fa045c1ff811f1e3e04f480d89a1134e374c2458d2d157a3214824c17b00fa0a1280dcf1f0156062c1ff811701b6406c17f899aa037062c08b80ab07fe047c78f813d01b606046428abd1ade0ff278fc18b022e02ac1ff811f16920ff434788bd01b63c7c4d089a7091613f42708539157a321480d817b00d602046e7501b827236bc14286ff0b313c7e0c5811701560ffc5a483fd0d1e036c78f899b09fa1be41f68599157a321480d8fd39fa605ea80dc59901561a3c45e8e0f1fed3c7e0c5811701560ffc08f8b4907fa1a3c06d84e111421be46b38599157a32140c9901b02f5064e09581391e3d062e055818b135a26844d38193032a137c06d902b89fa04f41d550278afe23c431e897b15de2e8a7f4c13d10fe13f429e8ab7157a31ac6258c85077a0eec791897b02f60d3c47980751ebd0b7616e8a8e9eb704f443f84df09fa14f455c8ab7157a2fa46ae8c4918d6312c642885b15f20ef41dd817b00860d3c7f48f2319ea25ec49088f311e20bd45298a931eb62a727f4c7710eca1dac7f48075194628a414382250e6e09227f4c7710509064e0558195031626b44d384df134213f4055868f117a036c0c98fe909fa036c4d44193831602ac34788bd025604e47da89b3032540066aa8fed90f62fea7f4c28f0a7a2af4642817b00d601fc6e749a99a2a30d20c9c661207a064a0c5c0ab032a062c06d8fe913360bfc4d44fe9831604f406d881909be06046428abd162e14f4296854109de120c66590269f9f202415887c89f573f9c0c0806b1fd9062e37c818a9cdf01e4651418b9cde2064055868f117a062c2048d1f1f56230c2e24d1f81561a3c2ca8193186e347a7d5cb431f9e1972737c6f91032228426f80ab0d1e22f406d818b08123fa47d58b3b0f121e0c6ad869f157a158c6428e6f0b813eae40c88a1015622f4347818b0b32064c08082a502021e246ce8dff1f553fa605588bd0d1e062c09c90210f12064c59d4fab91863b264c981209bfb24b44a9485b86a2210c1c741938b32040405588bd0d1e062c30785e10242124c4c9418b8316064c7648ec49033152c055477b8f6a1eca341c2b107250b761a78bf482e313a439889fb1fd231247fc817084031ff4592417193f6312440c887b200102ae055867f14420b74055867f02e2216c3a28d4304021a0a1d0c08107411a0e4638dfd1931080605589a10ef621fc34189ad02e219fc42d87450c3e1724100877109fe3eac246853f156e33046de4e4f9c9e16427d5c0ab10b60a3a7cac0a10b89216e34182dd015626b44d089a704021dec6e981710cfe231c7ca868305ba02ac4d689a1134e08043bd8dd319321ed442f84e10ee213fc24583ed19aa2ae455b88d30e6e3124625895312ae3c8c48f8b2310b5374e270813b0ee213fc43f8c35156e325c6358c4b155609bc1dd83bd19ea25ec0268455042a085c109891f11e20d7c5338a1116062a540ef80750e6e38c23bdc0ab0ef61d140b88dd28ef71dec7d54d8b99520b9c32b477b8d0602ac4d682010272268427f89a7186a0b7433f81710ef6231c55d8491156e31ac42f823307760d2c61782ab0596122c04090488ef705c4815877a82e31a0c05589ad134e0b7433f80db023e042c5a481711b16231c2708f7d19321bfc823c09505f6410616583429ed71ddc701c0930d3d1e5644887950b4619826c5c0ab135a269c16e811f09c2036c3418201134213fc6b2c139075534566c58abc82e302ac6b280ab135a269c16e811f09c22d2406d86830402268427f81390a7a2ae455b8abd17d2325c6358cc1189632146bd817b00d6345443f877102e22aac1de83bb04de33d40e882df042a084c48f806906be15f4535863f15ba176a68ac0ab0cfe3ce46e74201815609fc10090411ed602ac33f8e031a861bfc055867f1a29380e05589ad134e13847b5848d0d06036c701807f038d35de6bb88e89e8711742504e03840202ac6b2c67f1aca34562b28d149acb0b745a4810b015619fc7a1805b1111080682080ab135a3dac246868313420b7427e853f156e31ac100811f1c06374a100c0ab135a1a0c7b5848d1342))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc3a18eef1bed06560558195063600a40b8867f03163ce4356817101b602ac449813d0302321455e88bf1fb20ff46b7811e9fc312340e34fd989be356c790c5411b331234142431b82e219fc0c5831b0d59331e5fa8b8717f624b436ac8d112a10c6e055819502e219fc0148f3905221594442889301b602ac09e831b0daa0ff408f810b091613842a08abd190a05ec035859e8dab02ac0b8867f00523ce414885650636224c09e80db09be10247ec85c7091a01ac66385408637100c14d902f1fc104263bc8e1a805302ac0ca818b02e219fc18d86ad0e86036c05586d5005240a46cc903b09ba258c4b38109105a3fa464c87cb1e413fa627e8fe8a0530ff460d84fd12c60fb448e8ab71896404c67a4d99831605c433f831b00521b5435687431b32262464c85651bed366627e90291b32366a814c13d0e86036c7eacabd190a05ec0358c04805305c433f818b0daa0c6c356885f0e86036c0558895005213f47f48fd507fa0fb44b18ab7123a312c4bc90138ea21e8a7f4c27f051e04e4246807f198e14fa7eac4fd02e2036c26e8fd50a791b560c581710cfe1ab442f80db01560ffc20183f50daa22fc69cc13d05360a24818848f0ee214340bd89f913fa325c6358cc109222a4413783bb15f234941de86eb03a602f41a882e51ff60cac4048b05137e2b6431f87130bb51b560b8829b0dfe00a60c581710cfe1ab41198d3900510c6e0b8867f03160c6c356466989be21fc81486d4863702ac0ca885f063619a40b8818b01b602ac8178fe91836047c09e84fd1ba630d41428abd1316404a7f4d02f007a036c76384df04fe0a3c814813b09fe14f455e8c851c5e3fa41f94669863605c40c580db0156225469c902f09fa41241fe808107da2af4642817b0cd240f2824c0db1d8e137c6cd827f051e2af409c807f202540be1ff8ec7052934e611981710cfe16645dc431b90be05c406d80ab169204042748d39063640ec20183f50102204c8178288a077036c0558f7d20560fca242c2ad090a0caa18dcd3902022d24274885f02e219fc06d80ab063640a436a83f3193215942e3806b05b240ec24950298ee21d943b58285091a150455b8abd18d63214814854907e540a609e84fd07760ef40bd834f008601d480dc9cd1fe71bdc34d431b82e20a243b8831a9fc30b642e346d589d204f427e84091b36261c55c8ab7157a2fa46248c6b189632141de897912f634047f5817b124223cc478885500860bd47968366863713a40b880db0156100c1fa8289206204f4286902f02f6261c3fe880913f627e43d58be91aba325c6358c4b1af62a4457c8d2507760ef47238cf11aaa25ec36a88c919960dec18d81ab13bd34e60808b4902e219fc06d8895046600a47f08d389fd735544bc897b1a021cdc49188f30f56092c0d68cca9fc313a46cd8fd5957a321437f8e0705093eae09a8f0d825e328a69cc1710cfe08cc01488bf8dfe0a6a014c101169215942e388c3005204842f08ed1112207e63bb85ec82e302ac0ca81f902e204040c588bf1a721ab245fc0ab117e326437c86fd0aca02342e341f99e1a02ac0b88c1b07ea13741f9818b01b63df40fc867b0ebe3ea644986ac9e1b05c444a8f0c9e9f254c48d88ef19693ce66128f0d8f1e3c320e4c13d0302321458b8abd13f62fa439883ab1f5215020b8c6f902e2062c06d80ab0cf6072408f81010812023c356885f1e7204f40c089f9190a33046258abd1e9e0a442b285c10afa167431c874b0b9218627a7c4fd0ebe366c4bc84df1e1e3c7e48e896283931bf40e4813d015605c406d8181190a2af40c58f1f081213740508d9b1cc93c7e0e480db02e219ec17f810b0946062c35688850b3d07260b882a903913aee13881d31d753c360c586ac8393062c33d81c901421ab47388232839305c4055840916920a940e44ecb8f0e33f273fcf0d0d59399633d86ad1fbe0a420b8c6fd0df205c26abc47b1cfd05c61468171027a02ac20183ff0316036c0c089f9192e31ac66082830ec2355c33d86ad10be0a4431e85650afa22226abc761027a21fc286895d1b7a349431e8a910776085c10986d3009e0d44732417182e21be46ab4dd78afa19626abc78f03163fcc3564a73984a1ab2472c0c502d505c637c8170839305940e444698ebe3f921d3c54504ed05c605583ff1fd604e40b887611bae19ec0c580db0d5a217c7d541718dfa05c40c5867b1faa1ab20b8c0ab07fe3fac09c867b0806062c06d86ad184a14340b88180839302347f08eca82e313a44fd81711aba216a0c5c0db0156062c1fa83f318360fdc6ab89a709be3df40e4439b94ae0bda0e4c0ab03160fd460d8d57134e137c1f989a1074e0fdc34788bd01b6359c55e8c8503920e6c09d84439c5e0a3a1cdc0ab117a1a3c0c583f507e6306c1fb83a71aae26844d3827f0393137c6b38ab71896325c06d81c902761dc427f8aab092609bc791804100d601dc10985c717ea153c5398bfb123e21cc4bc41c989be359c55e8c8501b60724095904883933b1c14282d90b8a3b1c14282d90736072216cc0290145072676389930b8e04842b18565039203240638e2311ca0b64221824f07ca09dc3f98469061d355e055818b07ee0fd41d38c1b07e6036c6ab899b0ebe07e437e8279027613fc0c08ec9989e0fb275ec08d1cf716742e241f98916) (q (ReplayFast.packedGroup 6 0x1fd242ac3090156017c1fa83f718360fcc449867b1a3e00a459485a58bbe178437e8e8882a31b5c36d8bec80bf0c2402f899b0156054433d86ad052215940cc85c686fb1b74444405f82a235b41be80ab02a21004202805f061216943b08a028b4b137c6b38ab718d61cc437286fd0dde0a040a48f0a874f03744e68ed30f261d4c0c7c6ef0d350546184818f1336017c09e867b02a21ab20c7c37d00be04f433d80290156169430f8d430b92158c2b38565031e0e9c42a83fd0dfa09e47888ab7157a33046428ff50c6d2156204869f1eb23a0a0c7c6e5031d16961be805f027a02ac38c83a70f262c7463e85a510aa0ff437e8f1104f1215626f8d5b039116962708fe51ace0ff21d3c37d00be02ac3b08759031e072637e8278831f13840e480ef01ba03a41fe848b1ace344455f806f18aa273478b41518cf60c2401480ab10be22f414885650c3a1724732806b030627e44448cc11b89017e33d8309184a017c356899b0612309433d802902a2063c6a185630ace1a7c807800e831f0c242d2818f0f06383c3a5418f805219ec1848c2502a202ac0c78da50b32003c6168992831f063c5b2405f8612309433d86ad13360c24612867b00520e9c30f8d43043a17842b185670aca15bc34f800f0f661e0c47c87f500be36921d3c3090cf600a41d387830d3e158c3a7c61d0c8a22221d3c309184a19ec01483a70e9e296c59d85991be11d3e014867b061230941d3837d015610243a7874b0b2a3f64609474f8612309433d8c5d1fd10e9e2f0868f1e7237fa1bec0ab080e0df409e83a70156101c1be84030612268c1ff867b00521ab442f8291110a15946a1861d0e9a17242f580ef0016003473280a300d60a0c3b08d3e874f02ac203837d027a0e9a2b8cd2f0db226421d3c37d0156101c18489a30cf600a4356885f0522221444585651a8618742f58bcb01aa399403588891c361b7436b869d074e1d3c3b08fe686fb0c244d1867b14e50c2637c80290cf602ac1be85710ebe0fd460d83f30612122c7dc8d430fdb159464c86ac8f9322543564147828e0b8c1de437d8df202ac1be84050802101c2b883090f9213f43af83ed156e312c67a891d12c61f243a686fd1e811f2624584fd10fe1d7c26f853915722adc55d8c4b092233d44bd8921123e274c486897b11e21bbc1438d55158e215415887c9065600642ae437d8df20df2234c4cb151d0df62348571027a1d7c01480ab0cf61fb427e837d0b92187c38c8ddd18c91fb633d84690ae204f443f875f005202ac1ff84030fda01f46ee861f0b9218ec57888cb1ea606026eec7190e9a1e4c0778c868fdb19ec2b8813d10fe1d7c014818319a627e4252c71919823772234c6f90cf615c409e887f0ebe00a405584a507fe100c234861f0b9218ec5788cc111962c446ca8ff088d302ac2b8813d005219ec25283ff08d21d2c360871908061fb413e4f778afa18f25d7c78f0052350c4b387cb175d3af620d893b12c53a8e038813503053a0e447810c99430ac419545a58f1e1ab43c78029046632842b2861d0c8e1704044c0891d4515c637c878f061215c435645a395ba2fea2b8c78f005208cc65085650c3a191c560456f8b461a7c2b8856f0b4a003a72ecf750cbd2ca630e8e5d165135ce0b3800e928b16747fb44a590fe1d7c27e813d094a1c6430f85c90c762bc45768c7d174214f44a28cf4894b1d7c252879309be2c7463e8d9a8e2f248410b871696631d8c09c8cd282a305442f08b2996622ca262ec5970b32003c2b38c5d0f660b5c3a788198d6e1f42347c5e10c3a1ad434f430981561a3c45e80291032228418483f318360fdc37c848b1d5e2b0c3af86fd1f72350c30f85670aca1a7c7ac85c500d63eec695827895873ac42ca898715831bf4251810c930f058474143098df20c22476c4dd0bc703bc1d545a38b42168c185cf770f650c2640c84fd114202ac34788bd00523abc4c3861f0b923af43af887f06fa1004202869f0d820c247888149156e325c6358cc1189609bc13883bb077a348c31f8cf51e461c5402688270b2224ac5618acc86133abc30f8d430ace159475e869f01223d6443f875f09fa0fb455b8c4b19ea25ec48e88ed15820c242f5800f0f6202240f7830b00d10c2600685e3061235ca560c41915813d662cd859d1eb21eca1bec87f0ebe13f417f813d0c762bc44ee8c7d077614f41f6837d07f93af66a185670c3e3ac42f0800f0dfa3af2807c5951fef02242e24987903213f40558719130e1d7c7fb8c6587fa31941f64ff7930e1d7c40c87191e1e3f3e6328d9a9e833c9414049879032228461b86c10e9a02ac014868f1d5e13f445e85951f9e0ff420083ed1e822adc64b8c6b18963fdc3b186fd0dde3254789881510ea261a7fbc5951eea3fa632c8fd98c1622227e7c5951e1e366c55e8c851f9e3f4e37e809d02193f3e2ca8f4101de3f4a7a0c13d1fed345e49189210d09261e68b87b28fdb04e43b1850d130e21fc7f3879300de01dc5898b110fda403c2a788d110aa3f3a79cc5950cc21964068816b0c1601542e045038a063d02777c32b06520b8c7fd4e0f81561a3c014874f0ac6383c322861c86370854280826e832b13a442d8d7b17ed062e2ce85c082e323bc47982f6805305c433f818b005206543568c250522221418d4df780f22fd218dc18b02e2) (ReplayFast.packedGroup 6 0x258c625891d19e92716014805f0cfe319233dc5650ac619ec4b1883312ce3af447546d1938a1b4469cc05f19b5347e09e84fd07412716368805f134e268433481950156138468f848b1a711b4602f867f0052178c055861f0b92269c4d08669032a27146fd83f307fa04f427e887f09be09fc6ad8771156e325c6358cc118962aac1de863f1e4625ec026845505ea1b447274dfb938a017c33f80290bc602ac30f85c9134e268433481950916371460d84df04fe04ec27f87711ace2ae455b8abb157a312464b8c4b09223214555826f1e460a3c03e86eb1c5e074c0ea80eb01be2fd46518a590dee0bdc1438323070a2a8a6e2c13d09fa21fc13f8f110ee22adc64b8c6b1982312c6a28147077618fc4bd8cf50a063c8c05e86d112423cd24e2c05f134e268433481950156347c02f89a7032a19fc01485e30156350c2b285670ac6187c4d086690cf6306c07789c5050a04ec249806b0b8a3d6434f49c581de13842a4484397ea13e47de467b89c2359c55e8c85156e31ac09e84fd10fe37140a3828500fa05ec06e80e919461bdc37582870e4a386a334c8430bc619a402f8cdb0cf5210e0ca85e30cd2210c05583fd00be19fc1f989c5175f13ec09c88ec938b26cc3d148438bc619a433d80ab07fa0fcc0ca805f134213f4421813911da336a421c05f0cfe00a42f180ab0c3e08746a185e10ade065433483f3134213f445e867b07fa26cc142866119d601fc095853f157a32140bd80ef04fd19ee02f8029167119a633488950cf6017c33f86ac8403017c100467b8cd222542f1805f0cfe00a430f8d43043a178442189c519b519a60ca848b0bc6017c01480ab081219a427d867b175e3adc40983ed0052017c75b8081027219fc55b8abb157a31ac2488c8506520cac0bd82e3003a32dc0598dfa975f19ec0ca866909f604e402f867f0052178c05584090c3e178410e8d43091622f44d08f1110862adc55d8abd1026020464b8491190a0ca46ab832b0de61ba40bd82e3003a32dc058826f04d21da437f8d6a8cf7178c7328baf0bc60654014805f1cca3adc04088130cd204e433f861f0b92122c270854115722aec55e8491190a0ca40bd82e301ba03a4651867b1bff1bcc3748dfe9ccb19a409c819500be19fc01485e30156187c2f085c9043a350c24588bd1342269c7888ab915762af42488c851086204c04086e906521bcc0bd82e301ba03a46518dff8e2e0a1a421c56f16fa2e042cf805517ad19a602f867f0bc600a430f82851366350c10e85e10ade1e8c02f89b30cfe02ac45e8daf0dfe2f5a2f1c19500be02ac3a286690bc604ec42183f307fa13ec4764dfb9c1e0eea421c6690bc604ec02f88910d8206543a2874309c21c640558d6715722adc55e8be91892312c6428dfb183603bc7fc8e2f092635ec124824b00de01dc1098b65145a2fd44ab84ff0ee2210c79d4dfb80be224405581950e861d1433485e31b8a13ec2708d67156e31ac55c8c490276374c36087190cfe0a7c6ff806f00ee28b406e8dfa945b31245f48d7b0492092c10a821316ca2fd44ab8953170e28b26ffc0ab032a19a427d805f0e861d142f18dc509c2359c55e8c85156e31ac55c8c490276374c38c867f02f603740748dfb8d5a217c14883bd07761ed45c688272059178e334805f032a1d143a184e1015637ec1f983fd027213ec2f14dfb9ba63774334805f11221b040ca87450e861384055848b1ace2ae455d8be9092237ec60d80ef1026020419586f309260abc09987949bbb017c6ee88909bf7065402f87450e8613846b38abd190a2aec2488ab7192e122c44886691ba61b0409c84fb1bba204c04083291aae1bcc0bd82e301ba03a46518a13050e085c13488858dfe077a334cdd3032a017c3a2874309c202ac6ff8285091a150455e8c85110a0fcc1fe813d01de05ec035807f0cd23992442c0ab032a017c3a1874509c20a142468541157a32144428c1b01de390a36fc6df04ed22160ca848b1bfe017c3a2874309c237ec0558195081237fc09e805f0e8a1d0c27088911ba61b0438c8285131638c470d805f0cfe00a43568291110a159430e85c7202217aa70dc13d09c2359c55e8c8502f6037455d8491156e31ac55c8c49091613f443f8855028e0ef41dd88e717ea0b948198b4310122fea707c85f0d5937fe02f88911ba640f46ee4df182ca3a126eec59500be19fc7b786ac9ba7017c3cf4dc58812374a69cc0811a223eec60d4d1f87e60ff40778f5a968705ec19580dd01d21f045c649c580be02ac60d80ef1685065602f8195138a0a6c37f805f0cfe00a44d68c659de2350a62ec77d0f45271602f829500be02ac1fa89c508060ffc45f80ef10fe34e24e2c19500be0a6c37f89c48e2f1c943b48716938b017c4d6820180523ada0cac0ab07ea100c02f83ff0e321d0c3a288910d82065409e80ef09d20a24818829b02f638c44fd8be91aba09241258d7b10b6084c0d189c5050e2024100419580be06544d6867a832b017c3a188910d8202ac1ff87450e320fd4201829b051201f407784e90a1a04e47188e2f13f627e45f48d5d189231ac1258ff9034633c443d8194982714bc7654b658d6610cc64d4a73804632924e9c19f1945215627a82e107791e3e26b8d048cf71e3c539430981be273202fc6f90612017c449867b10aa266c356488b91f2))) (q (ReplayFast.packedGroup 6 0x424e014872d1fc6122c62b509180820134194508f842a423657d8b871259422e5478ffb17ea03e41c9508989c2054a842c0291fc6122c842899b09fe1d8c29f8ab7157a2afc64b8c8518aa42043c987270e361b94143869b1fb209c40c08183008203844e650859fc6122c01490850eae1d7484482670a7e2af464290811fb23ff2844c0291fc61bbc57d869b21122af46428181030603840379081139942261f68d6709ee13c4843c4db151d4216014872d1fc61e4c58e88cb18fa0fb46b384f709e2136c5478d0521023f64669818100de420e0708bf4a10301dc0768184a0ff01f482c49eb83aa141c23e89eaa0df0ca419187bb055a33ca63cc0bd096a31e2833c85f10fe419a7f1cfe31e6f41bc37c8f37027204ec1fa907ca0df41bc3b18f37005203c472bc72f1cad415e28590569fb304cc7ec507d912a41ee33788c688570924122842b194941e643d8bf687bf03c439783de89930d941cf41cf887a073a1b5c36b099141de0358348a0db223c8364ff781823fda50bca1703be332c83ac21504d141be79b86f9134641bc510866f027600a4078872f0302321458b88baa0df3cdc01480f10e5e41bc6428b170df2268c83490738ec21e4a838c7570f25134610a84d0a0df381c1fa506d918a0d241658290a09b03c403c80710cae2c0c5028ad90bba4132835c245042e2bea834cc2520cf19bc3565065944a33ba787c4c5106a24ea4afc95f12c610fc3e68f0ea0c7217c4634af5923e21042e6887315e9418643a8d549ee706344aa8f7312ad417e4098d1ca0bb21ec806497d9262125c2a6897d1189416e42988410f5513462688248a0a70924829824aa0b304e40c150578a0a2a3a82ac84b17f53afe4288ebea0a7109c14941b1877a06c445b4ebf81f634c475f8392a0a33d441c94ae595ca2d5a827c4ff09fa056264ec269193a30d2087c103021d41365f48ae1049617ec2a881b4a0971d7c63fcc7f0f250b761a682dc97e312d405e8bf0a09313ec0a4826e9c5b38b41c6503d94ea2e4a81dca1515f6077c3ab826ca063091c817c53d146e2afa5f3cbe70f2540b63b18761184940a626684f10a7a2ae45f48ce5048d403e3ee832b064e1124028859310e20bda381c7030d561a6a7fbc8290bba3be41b04ff58ec61b943c9871b0d353fa64b388df0d3d3f9e4068bc49fcb232c63e818503023e1403880791fb304b46514fd590a222d27e8c4ff1b2d26464c8857112093ef64f088b89f73147c1f7854c9f5321bc43681689edf23cc4bd46af8d5e246a7adc15d001d3d4e4258f41900a22e236fc861107e22d236cc6d90dbd3cee2cc800e9e73293c1614f218cca3f42789c06b1b613c3e35b88ea9c9f01b403a8bf4860b123c03e8e4f06510b561b2836305aa0b5c20f8305001d3c3603e832a9e1708bc13b4ecb85960e7a75ec3e91a4d3a1e03583429a4320346904e7f8506399637e82889ae3228c3be85d79ae2175a3e4c07d091a1f24732832b1c8632144eb8b571cfe3a1655e85409cff0e0c45c4e6580fa393e53189d703091f263e48a630922275c55d8e2f02723ea453dc4ff07d91f2603e848d06561f2415882af027213ec204817b17fa27e442f8a7a8f9301f42468fa91a561f220dbc6f7036d2ede3b1813912ba09c42568bb69c373a8c07884cd030a060403c8f0d1a0937763aa875b15f5343e60d8d0e9ba70b2c1cf8d51879e0d0a69ccc1b118d347e03b806f15722af455f8be9190a315412481810f2602dc3aa875b138b1bbc5f948bd82ba3a1a3f6c27b01e206040c2812f026a273400a824b048a133409c82248cff0fb429f83fd014211c47ab467b80de2fd2334c8d315f5178e2cc808f0b89101e2a785c6840311ec17088f313c90656244832a815703a4734405f8ee22f82014c19500521bfc2f14029832a017c4db80ab032a101c02f867f0cd219ec20084dd080a122c1fb80290c3e350c2e48be109f614dc55b8cc11de219a433d8201015606541fb814910fe354233dc6690156065420383f70802017c38c87430e8a3c3c5f08f0315722adc5f48c4918d63fe433d40e381c6084c124467b9bba02ac1fb805f17c2052420384fb08023c3c3a28719080a19fc0c380f51c1e33c2334c0ab032a101c1fb805f134213f4202848b0802269c26f8539156e330445e867f0052374c30f8d430b92159c334887f03322f842e28771029215f431f466982ae2e022f1c05f030d06560ca8d390cf50656334805f032a02ac2f183f307fa04f40778181190a2af4368c4dd1e063c822f1c6690cf6017c33f81950da2178c01480ab01021fb460d813d0c3e060c2e489f9192e31ac66086ff0dd21bcc3d182850ea236f443b8f128fdb02ac0ca866900be19fc368867b0fda10247d447ed8102122c7dd8d1f183519ee05581950cd2017c33f86d10cf60fcc1fe89c50bc609fc1478dfb0fd9331e42d84d3071e0d3c6634dfb891a13ec09e887f0ee214fc55b8c9718d6312c555826f1a460ef41dd8cf51e46074c0ea834f0e2a371617a8223197e29624e2c6d10bc6017c33f8029138a39fc6a149c5815619ec1fe80ef032a137433483f3027a017c36885e31faa366a3f6cef1138919ee33d805f0cfe1b443f689c580be19fc2f180291a8519ee02f867f032a1b4433485e3005202ac6a1861f0b92271427e867b07da09fc6e28ab70ee2) (q (ReplayFast.packedGroup 6 0x21c43b0880f0a3e1454210852109da22dc62181b116b21b9417082e3148a0a3450b8ed29c0321b43b8863c9b730ff42dd4da59126306c5fe4b7f8d62008c64d4ac1849209a412187351ad6000464d4a8b8eda077a3f6c83f10c622ca341c84b0d051ad62c08f5c8cff044433e8b7e8bcb1d8c3b088a28b5b197c33085e51e7507e61c78f510a81064e39688590c05059633780a31e1219bc0518a2102ca26b437e866f014628840b289ad003e0a0a0b2c66f01462884014907b110e05940c9806b03f2007c14087ed158238020fcc0a320f619bc0c9806b04661ad42e2419382ca00bc3378193064607e40c34323801e128c6d641f98cde028c0c9907b09fa059433f8abd190a07e406d8a8a83f319bc11986b511121f3c2b48c2f0d3e035c06781f8832719bc0518a2102ca00a400f8f6b05010596051907b09fa19bc017819307da2adc0b28aba832701ac03e81570336040c1914165989631ac24881650dfa00bc11987b50cde028c510885f091613f401489a7136e138461a873915722fa46248323015a040c0c986eb05c2239c4208b8d01ee39a2191c00f011236b20b2c66f005e00a485a86fd13660c8c007859902ca16b2191c66f0146288427e86fd134e0fb455e8c8515722fa401482330f6a217c85a80ad04fe1ce4078817b026a138427e80ab0492092c0d189cd1aaa1c3c12ac6eb0d35064e1db8323069636e2051c3ff04aa10040148c25014619bc73380f10326321455e90ab0d59064e612802f0cde06040c2812b0272064c810806b0f12003c2f28da50b2a165c2e3869f0ad21eca733cc25080219bc1478279210a1ab2560c1071bbe1664560425587fe028c200802909fa09541f68abd190a42047338f6b84f21fb627e83ed157e315455e8c8515722fa439787930eaa1d6c37787ed0d35399e09c8ff484ab09547b583ff0cde42c485480a3051e1384200802901e21ce424586ad214a2ae45f4824b157a3214624802f0f6627fc2cc800f015a0db42f28fb5107205ec48e807700de399a4ffc9ff00513dae33780290f5e1ad42e28f6b178d1ad633785951c061ad212ac0a3051e100433780a3050a04e411983ff09fa00a4078867f157a32140bd806b0d6a1712051c3ff080200bc337802900fa122437e8255184a08cc44384fd014642dc078853f216a2af44d98c8502f604ac14585c5202217a285bc27f216b13f4859c4890a7e2af4642907e8147166405186b497a723c4367897a8d6b2f4c2e342558dfa0ffc244840100fa00bc33780290d5a269c4d084fd0a7e2af464290b1216616642ca800f01461a7c2e386bb0d6a15a43d9836d0bca20e47da825502f6131c06d80f104a542ce20086fd0cde1714444901101263a9434f87770cc142c633780290f5a165c4ffc5c5012627fa855cd6f1335429e2b682d700753596244854088d3135c2344d63891a14fa62cc8950f912d2e27d8d6480a7074c03982e30286014a440cf2f1c3a0892017c00b1102128c01785950cde429a440c6fd07c11f261f988c689271f344b343e187c2225424990ab027219bc00582330ada1f24612850d0f6a00bc42f8595002200a44408a5b1c0603cc678819d1c5d22061f0866f046615b42e3449397c219bc00583e1046615b43e4849304fd1f2625185c6892700bc2ca869f005203c41f082330ada1ed40178651112a309442f85950022002c33786a10b8e0a2452d80930912137427e853715722adc6ae8ae1189231ac6788135025e195c5818ac515b2157c24989a717be1e8a249c4dd0e72216442d86011b4217721f0c02f0b2a0044005866f005242a4855869f0ad6171c04b8a5b0056024c42c83e113660a2424484df04fe124c3cf86ac892700a439c87a30d7e42944678c5887c300a433785c7012603cc03586a1215e122426f87c9134215042498ab91fb204cc5f48c490dd61e54143874107c2358a3e4c66f215e137c244802901e621643508bfd081242c43a8877d09fe14dc55c8ab7157a35746258c85071e0e4c71780b9056204cc5fa8b4b0f9235543fe8823110142c63d1829f0e8142be4d686ac9f5b3eb42ee50ad987e2552855c66f005e165461690a7a14e171a017c66f005d42a64d386aca14f15ac34f50a59a5a269a017c5c5005e2222851c99b20d142863728286a1333f8c014826f213209c284fc4890a7d427626e853ca133426458e88cb18fa425c84dc53f0a7a11cc23f84ad1a0942663c986c90e4e1c6c57d8287212e321455e853f0a7a11cc23f84ad151d425e0c0818301c242560378ca29feb00a47f183ed157a2afc6428c550302060c070806f0dde27347fa50938e4e1e4a848c13f1399422608983a2a05318d431d804b0b213a061b1841e803f42147f1801f133613fc1f68abf18aa35b43b180290e5e1e4a00fc6fd210a3f8c84480290e5a3f8c2458541157e31543c9908500523f8c245854115723124396801f12aa21642008abf18aa22ec81688c6803f424c81687610eba1d5c3a880290e5a3f8c2458541157e315445d8ab91892063455d8491156e325c5708be91142421437e86ef0df2027457d8c77170e2b1481489571d02007c489892d082a42446b5502980521cb47f18841125a104c25c8153049203dc814401f8df21bbc7f180291d0224b427884b904d204ac32f85c90bf217fc00f855e9d0300a44128e810bf1) (ReplayFast.packedGroup 6 0xda60148369053601fc0ea84370272141c6819058886f01fc1f483631a4e107c15582c7102211e41958c7b04090da61b4834b086e107c1b184bd0272141c75c8d271dd20fe275cc507069600a415583951fae11c47ed849d05c2203c1da8eb906493f6e2838679005207541348a41147e2a0450e83bb040a217c438806b1b9d3f5e283854d134a0a6c43781d507763f6c13444378052399c7eb83e91a4e0aac169843d086e003c803829b00fa11e41028a1f14c2203c1955039934a1532803c1d103aa02341074fd7869604e42838ee886d30d2c1b283690272141c20f8e671dd30b841da8a83148609a40ea829a9bb71d0c4d5896712c6131420f843f11c6238469383e91bca002c06b861f0c4215e433c4dd1888a37043a189ab1636371e4b389630bca379400580d70c3e188433c87cb1ba117964d5874312c6259c1d183a507f20c4c00580390c42350c41985e496370fa458d83a29b8313542738a8e963728941b283e90e8626ac6938967156a0c4c01c86211a8617962f586668a4303a407780dd01e2036c2908ddb0bca0f9c7e58f9d1a9e0e8c20f803d088a2fd45f38b1b1b8d2f9e26684d9151d17966ed8237048217946e08be71a89376e2f28ddb0272370427d853d156e2afc64b8c5504de08e43c94dc1827203c401480ef1b8214842f280db07f2353c1d1834b1dd214544cf82a1093a1532774c86f0a1a0eec5418a4318aa3f5c1374ddb81e203bc29080db07ce376c1528ee89faf08e47594ddb81e2036c0778521054a371e1f38d4f1dee376c6e385238a2e148a6e0c0f10bca370401488470e621e4c58b8c5f1ef7200445c4dc181e200a42f287310f262c5c62f8b1d148a232c5898c4901d203746e081390636060c7bd88b510de3b64432886b17ea2c940208b8504d6085c11b892d12a93dee07880dd01de03a401485e51b8204e43988793163a232c0c18a4506362c4c624883b1ef621bc76c886b17ea2c940208b8504d609c410b82370a0e24b48038d049ef700a441d87310f262c746218f7b0fee1eaa7bdca6d139a010c7eb4f5d8fae01144e44dc181e217943988793163a31f4465852101de0f9c7ae84e1186a029c2a084ed08e2370460688a3059641dc65e4dc187ce3bdc6e04f5d81e2148407780db1eba0a841f38d4f1dee145c1ee8365012a376a7aec52101de03c406d83e71dd33ba4783cfcb092d3ba61f38d4f0a2e3bdc77483a29cfb20ec81c45898b1239f2774c3e707a60d9478382c91dd2003a783c3e706813bde1f382fb1f391146137845104d52cde40b8f0695870f34617467b87ce353a290c5e501e200a407480ef01ba036c85c85210e6242fc3c98b1d162e232c5328c5f15862d1433d90bd0cae27345238b2110c2219c3d54b2187d200a45a2851f1dee01ac040880f1172205c3d587d310d2199459b8b2919de0f8c59085e10bbe0d8c187800f127211ac2b389990c8a170277bc51f07d2060c09583e305be203c66bc329064e1094162467b9db219ec82c4b45900a211c45c4ac38e621e4c58e8c7d09c230d42a084f709e211fc5478d0517ea3f6485d452181e242e401485e501d2037406d90b50a422d1443786f90cca2b0a5a2c52101e242e406d86fd168a199475885950f063a2432c452181ba03a407880290bca42d407780db027621b466b88710dfa267c29083e91f96026c2a64cd78276179407880e901ba3d744e68cd71482325c5768b110f261c7c76986c51ded335e07480dd1eba001c5078ca3139a04ec07885e51ef601f484d8ed30f262c7463e90c103be13dc66b509b8d32426c3c98b1d162e31f45768ef70da64306138826b09ee0a4c11b847f0a81426e11c90c09ef704ec2f28cd3047243047694f5d827617940378cbd19a627e464282390482325c55e826f04d6150464f84f10d9211fc7bd4cd7a13609ba5a2c0f10052179407480ef01ba20440408f5d168a04cc0c18cd313f227f44eb872b04721c7c3718c9715aa2d5c13582871172013c5838817218621725a2c029010220447ae86571606273459f8b45218a2c7458b88cb18be416445c881719ae2172862c7930dc63b4a861c7bf0b6535ce32e89871ae54306364826aa17f1cc43c98c43162e1fec4028c5f116a20ec3d589cd217b04cc85dc06f19a542e606e80e901e200a42f2885f216942de09d8139114542d640788b718862d643728ed31196273409990b180de060a855c82906bd3f5e52289dd06360ee440e835e9f6b09bc22881de9ebb22dc6218b590dda1b8c38f88cb050e3f640c145e581e200a407480ef01ba036c3b0875d0ec63ed442f85e5112e04e43da8fd7210a20440408f5d030634244fc89fd18d612441de83270652111c2808425058a292c68250858cca159430e85e10c8e410e37e84a30b813f5e3b08763112e1be433285650c3a17847eb4fb581e2036c37c85a49f5f060c4fe89d709222d5c1938329117210943e082c49a131f940288d089ed7109c2a04f5d810220443ae875720b227f44eb8ad516ae16cc3768afb117222dc3df8ed88b4b1d843a886650b4a1a3a784c6650cc217040b38bd6903316642ca85970ade003c34f87b317a20b5c40c468f8cca19642cc85950c3a187c2b3868f001d3a263328e698bc2177c7444e6787f2353a5f8c1df04d1285e1de83bb05c20b8c5f890431f5e09a2290c5210a3e)))) (q (q (ReplayFast.packedGroup 6 0x3bc2b0805301ba03a411b88bf16722244360871915520a6c01488e9075221bc286813911622d3c4858c4900da3cb473e8dfe875322fc1fc8d4f0a2a0ea2474c0db01e203bc290856100a622fc5a98b6b155224e427683a98cf20fe46a788e907521e5c63243a98ac20ea449e88fb0fd2107c7d78d2e927b19e4620893d1122319249ecfaf12790ea60148fc1075220c41d14fc199fa34bc6ed889111fa107c7d7c4c50745376e33c8c6496d700a442f88710efa2cec2ca8891167124e6078802901b603bc290856100a60a6c06e80e916d600a409c83f9127222d2474c67916722df44744b6b90021fdc5b54b5381b603c406e80ef01d214842b080290a1a21bc6ed884710761fdc58287ab14ce27345a9829a9d731dbc0eb8e4992f640141384ddb81e200a4437850d0a4204e407480dd1bb61a5434c88f10ede25ec5d28a4504e202a414d4ddb81e200a440087f710de143406d80ef0a42158411b8ddb14863ae47248f2d1726317c45a4eb981e2143406d80ef0a42158406e80e9046e04e45ce8c49041a362c14d4e49805220043fb8cb5121a25d26edcba3172a3cb465a8951120e25d26c5c72504721cdc0548268841b3cb41064aa9955203c40148521134a21bc28680db01ba03bc074856100a622fc09c8d8b06960eec54189d715de371c5938e01197a22d4400883b1eb9371e33c8b3916fa22442ca88890b8a182c52d80cf0bd9362e078852101b603bc2b080531a05342645a8b6b90762c143d58a67139a2d4e09c806d03a6060c0ed89f906be325c83a4aa981e200a429089a510de143409c80ef01b6158402983f912733f045ac490b96b2291414c8b4f18923cb46d080a904d2242c00d847d0409242e5ac8a45169e3124134827104721dbc47345e5907622d22b0c7431356371c2f2405381e200a411b852101d203bc06e880f0ac2242c14d8053155224e25a1c1d3165b06841024aa980fa22dc83f8b4510d627f42488aa8927300a4407829b091e01f41f4851f165a27f4248832905be24e445b8b4510be21a43d58e4907c627341b2803d02d924e603e848f06520b7c49c4b2d8a3e0fa44d28cbd0cce1df44518cfd165a24e423587f1061d24e61f4851f1146269449c4b2f8ace186a029c48f00fa26945ac88cb14ca32f419482df00a60fa428f88a3127330a472485a9144a24e2029c48f00fa2d6437588cb197a29941948d0906562d3c6248b570dee04e402982e5171a2d0c5cd88d10e4a255a485c5211216123c14d490b81e200a441d880f12162d4c5c9490b81e200a441d823712161c944928954921708dc078802910763cb43d48561101e242c20888d512a2207c4588b51131e246c3638afb16d623da485c52112161bac14d490b846e03c4014883b1e5a1e9c290880f01d203bc06e8afb050e293465182c500de0cac531849103f62d44458829b166e074c6ed456181e200a4407823701d203bc06e8561169e2d645a68c49148a29946258b2f0f4e20ec48f88611e5a36844a888d51c4e23c44858287212a362a713c97312ea1dbc75c4d8b86520cac1628a471b16195c63b8505026601347134b2f8ac22d644658b4f01e2148407480dd01b63f6c5974dff9606273456c8faf0d352cbe65e818320b204cc7ec8b0315b2176438b90b91bfe199c85a84a30bc22e04597889aa1731bdc84d50b5a1563a3e333859511223a3a855c6790b8915860788029101e40e42b08fdb80fa3f6a81cc83b10c222c22b0c0f100523bac40780e901ba158458189cd17ea328c56c85d91fb6123c37b90390f56219c47788b121561bac48d8287127e23543b4871720ae2e744bc50ab96e21c5c84dc6eb050d40e60788b450051401e248898f065205c448d4fdb8a420a6a2b0c0f101ba03bc074852101b6158204bc567012e17027d7c5d90e2d3ae657d90569ca70b1452787aa9bb708fc1024b818cce05845c04561826600a440785611dd6199c5a288b70306217c433886f13f62fec5c08dcf15ba05842ec84a30e2e374637b8cc98dd62bea2b0c02901022d1445b886710c21eac5fd8a4f139a2b240998d071f5e27f40288ad50b661a942b0477b90da332465e45a18052217c43388610cbe19845fd85df0b421dea66bc3e906c630ba554ca9b171a291c66b43699076272211bc52101e203a407780db046e08f41b48133053601b40e98fdb1ca60fa46e8851f134a153423882051552287a6e8ce530bca1354273802903a601b4099880f091e37441028ca91a0a287c50c8a4718be298464b8eb904d209ac4b888b09637203c464891a8bcb2c6c6ed85e49fdf3fbc1344e5385c6074c03690071ca6287c24782049ca729847295007901e00a27edc36901e203bc29082370536074c0368133007a08f41fc8fdb200e060a474c74311221cf42ca88e9167609cc44b500793f227f464b8a1d04d20814276850d08e240e27edc3f91f393f5e0c18ee993b222e2750c0711d413ae6423883b19ae0bac5924dd183b20b9c23d850b11e6116c23cca4304d10da6290829b01ba03a45fa80db01e203bc29083690bca370426a8b0314ce08dc0ea84790272141c1348a41150231ec1708d0387f20e8a63dc3b5077a208c1af44bd827221c46de90ab077511e606d80ef06d20fa41d1436981b603c4077852101ba03a45fa8dd1047a08dc6ed83691b8110de48d87c50589) (q (ReplayFast.packedGroup 6 0x1dec27087191122182c36087790b361b6c3d9879f06da20e467e891d09da254c1348907122a08544f182368df700a4191806b216a19e459388b9116e205c43489930df60f9c485803d001e1dec1b28891185e1de436d82c70f3e14ac67e490b8cae279c04246fb891601bc00389cd14a61eac3de87c112360c9422b82f6864701ac855405781e2014c06d80dd01de03a4290855d127a2af46428cbd03ce1bec5cb8ab718d62ae433c890b00ae0024006832280af2c0c533867916fa00a402b87190e86224427086c10b2a025c00785e10cb6187432c812b02c2159442f84fb112e0eec73e8dff06be234c7c7490b81e200a402980db01ba03bc07485210aba24f455e8c85197a079c33c8b7d0df62e5c55b8c6b192e00f409980570e321d0c44884e10d82165404b800f0bc2196c30e865902c2159442f84fb077a0bb444b804d1cfa242c134821516a5015e33c805717aa373a49ec1e70cf21764651803d127a150429f84e109fe1d0c4ce8c64927b122c05087bf186a13ec49ac3e71f39240e49a8838917f0b2c3d947bf8cf21d0c3bdc5c70c3e159c00780d501ae03445f146fb8cf2232c63e8cbd0df6122c0508e8f0b891bee2a0853f09c213fc3a1899d1d6d16160e982048abb0a7c02944bd8cf2373a131c4f109ee341211fc7711b79079e37f8029101a098c3a181e7047e2b5c5ac88b71172217c25e88170aba00f4099818313fa32142488abd0bb2295c5678b0710ba1efc3e085b30afa160c2c28667130e2f54807862f801e0b241d445d99f12240c7c2455d902e00a44068657000e328c59f8a0f159a21743d287bf0b661bcc3748593050e04ec65e862f042e27e464b8fb504d508fe4658c7d030604cc7ec8bf5047d079e131807117ea328c0f38b5918fa08fe7c28f8917cd079e040806b0e8600a440688b7097a0f9c1d48d4f1f9608fc164841f17ba12543338d430c3e2cf42f086bb001e079c10744bd8e8600a4593886f08f3199c3be845b933a1e8a1d4c3e71a9e3f2c20f8c67092a0cfa131c029101a098c270847907ce0ea422d8d2688f320342458d6701022aec55e8491190a317c1948d07168a22dc45c87df02660da222dc4e100522034155823f0916359c04086fa8753138427f80a7157a317c45b88b92072219c4238bfb17ea04cc0388c8e847f0f9c16482c7059614ac606835d001e0d9411f83dd167a319c19783310d3a1aec0fbc1f7041d0d762958c0d195e0f9c7828a2506c61ecc20f88fb092a3b9a131c4e1027213ec61a8c8f157a01c462f8bf5116e22e44238ed8847f0b1c165852b181a32bc068896a80a71484029829a84731c9439b8afa846f085c11c88c912a5014e37586f70aba14843bd89a501d203740298769042e08dc5fa813303a609aa11bc0db01e203bc29085610ef626940298921042e1da411f855d046e03a406e835d03a607545818ad904c609bc2829057097a235451b8b9512a5098e49082170ed200a409d8aa504c62e744bc886110ce17645fd8a9717163efa1aec5210ef6269411b826d04d6141482b817908fa06844e34053847e1574290877b134a0ea406d80f101de15840298237005203a406e80a915f60a1c7ec8ca300da22fc1ae8b9714720a641238205042a11f21aec28719462bec5358a4d015239f41ae847908fa08140fd845b0a16415c47388c9108e0b044ea48bf8036068482b826888fb11f42438a8e88b70a640fd8e7d117e239c4ab895511e611f422d88d105e632d245fc84717f6219c3fb893c847f1574290877b134a03c401480db01de1584029823701d203743928239047e02a457d8287149a3f646518d8b04d601b4285896f0a0a415c4648487040a286c62489df12a2211c160455d8a421dec4d280f10052036c07785610752014c11b80e901ba28f451f8c49143a1bdc55288bf0ed202a4143855d194620ec48f8e7d00da254411f891704092a966248029027604cc7ec8dff050e1c9473e48bf81e20374074823701b603bc29085610dee290c5d18a3d18921dec4d280290752014c45f855d1076218448f8973121225422aeca3f143a02a457d8c77050e29ac5628ca306ba01b423c855d151e121c596455d949a290c01484110a1623cc23e845b05e60afc5fd86ff108e2344400855d154922fe5218ba31482321451e8c49134a00a42b08ef707f21a5c49087250e2e39f47df8d4f0a2e2aa46aa850b117d2aa6014885f10da0f740c1807f1b8d22fe6aa8973177a1414477806d03a622fa4b5c61d0f3a18823bdc0db01e203bc290856100a60ea41fc8f07075203bc29080f101b61584029877a9273074c138490b908e239c5c98c5f11d3200445748bf8f562fec6658afb090e068410b89c688f3141410a847913d91dee1fc854d1cce145a25ec25903a602a4392896a8753036c07880ef0a421584029802901d2037455488e9075222fc437850d02721dc43bd8b270362010c5ac8b4d160629144ee8cc114ce0c6c25e48bf81b603bc07885210ac2014c06e80e9155223a41d488bf02720a6c59c88910d82242c37b893896a70eec1de835f14ce2c141788b02927300a441d884710de143449e89dd12720ef402680a91bfe1da45ce8d54927b2de45d28d550ed22bec6a98a4d12ea0b0449f89231d2a11f448d49398a1a29144ee827104d20eec3b482151a75242e29080f101b6) (ReplayFast.packedGroup 6 0x123415587a1133a13fc29f8abb157a124464281e7101e3c320f3c3a307ce0cec2e3807f20b1019602980db00ca0e8c0f380d304a5079e06d805300ca0e8c015843d11fe00d44b389650a42131420f81eb054e26d40f3820b040e25644c182cb0b7a11ba0f5c93b133d079e21e803505b61eb4262841f054e26d41058207037a26044ac898308de1a7c16a86e100ce0c32032c02b006e014c06d806504a610f447f803512ce25942a58521136a0a9c4c089591262260c1058209040e06f420f81e708de1a7c20682db07921b843e781eb0bce19042ba4065805600dc07680e100a60844126832308361074263822912c625942a587cd054e1a4434e86b900ca0c4c24f8009005a07da032c33907ce0b2419d813909f6003c107803d03a201945fa82690b8629044068c5f116e0dd645c88491db10c8e029824d042200ac1ca80db06ea258c4b2854b087e1f342ae82a7083e08c4005831306720f9c19d832d027213ec10781d108da09a45208c9718be2adc29f85a710be21c441c832286eb00ac1ca82ab006e03b4118800b01aa03340f5869f0d420dd4407831312ce152c4da848b081a25fc4c183e505be0c94531849113ae31545a88abb117214fc2fb87930eae1d741339097050d0dd6029824d042200ac1fc833907ce0b2c19d832d058e0a9c09c84fb083e083c0e8846d04d2290464b8c5f156e14fc2d3885f10de21c449783238f661fd437c859683d700ac1ca80370d3a0c8c1fc82cb058e0a9c348841f12ce07ac0f343238556203c18989670a9626d44c0897f1306122c20683e505be0c94531849118aa2d4445c85f70f261be43b085950cc5079e1fc8339065a26d44ac898308dd00ae06d83a50056034e26183228057014c01b8d2901b60e9412980d312c6259c262883508821af45ec841f0f5a1f2c0f383c1051e12345d68009001600ac1ba83e7078e0f0c03e86ff0b8e170c33687991a5616ac47e8cfc83cf0a341f481e717590f06153820b0412081c41a84c506961a7c49d88fd078213ec4b543c187860f04237496b91fa04e4206834505be11941da8c6b169a2adc29f85a710be21c43c18cfc8b4f246445b40d381b6014c12983a5069600dc694854b01a6259426288350b4e25ac15389b50376082c10381bd130225644c1841f08de1a7c16f83c10dc204e427d83b50afa1654541876110e22bbc31e496b9276267249ec2050d271bdc05445a799b613142a582a7136a1a4c0dd820b040e06f44c0895912fe260c20f846f0d3e0f043708de50fe6019c06b80cf0b4e197a069c05301b6152c129803717b21f2c069882f8dfe15e637c828e81a71af4069828f0f422eb401585c681a70a9c10485c30b8e18947ee403780a6036c3a6803701a615e44b18965105e0e94693834b06c6130c09c82530a962f6427d85651a86188433c86650b921d844388dbd077624564ee8af0905f1d342bc896512c610743e688ff0d22094c34e85631d5e12fc26182291d62188433c83a30bd61e2c2a587b1105e26d448289988af3106c3a68931098a131c1d183a504a600d42bc88ff122a259a47fc7cd17b115e633c828f1d5e0732069c03700a61d3406d8579042208c406a80d30c3e18841d183a50cf219942da85630aca1d8409d869f0d22259c4b282ab0a9614844da87b3130225644bf86e10fea074416f832d04d6122c4078a4114c20c92348c43f11d515e601b80530e9a036c12985790ac615945ec896712ca23fc30f86790b6a1484348869e8a4320d4290892e922b26d42a546918f6624ec47c899f13021a4247fcbd912ca259c11b87b30d3e24ec47c859b133e26044ce8691854e081c370457981b6014c3a68253006e350c31086790cca17243b0813b046e15e406b83a3074a0aac2ae843d12ce259420f854b12760a9c4c089591306082c10381bd08de1a7c16f832d0dc2122c407857d064a18dc5778a628af3014c3a680db04a6188411b80371a8617ac33242378f5e3d9a01bc0530e9a036c01b82371a8618842bc855d12ce2594419893b133e26044ac899d0d222f442f0823104a60a9c10381bd11fd15e606d80530e9a08dc3108037074a349c06b883704620dd45e4825307d20f1c1e183c11856036c6a180530cce2f4415382090372081c034800e8abb1f345ec8253047f03541184237806e014c3a680db046e1f2c35c8bd90af2094c0058230846f00dc029874d01b6259c11f83a5167a1aec129823101aa08da11fc0530e9a25944b3803701b60c8c12986bb167a08fc11bc2370c3d0c8e0698230847f20d430280d7127617ac2b78bc9130225fc330403780a61d3406d823f04a60c8c01b86bb167a15e41d287cb098a2592191c0db00a61d3411f82531a860c8c7db89650f4224c42628521936a152c1d1432397b21f341d284c5046e258a11fc41b00a61d3406d84c70986258c4b283a50f9a23ac35c8d43046f1be43d041e7801637920bcc86d047d015e62888b480a7015c0bc806b01b603c406e80ef01d21484029855d127a2af462f8ab71982079c01490b5064615f411b885f116e22d431e86390fee20043b387bf90361bee2d185da846f036c07880ef0a4200a402980dd01d2079c2ae893d157a317c02b806b216a2adc6608179064615f47008abb131e2ae46248491192e19e437d880f1326171c4858565007a0104021800f0f7e))) (q (ReplayFast.packedGroup 6 0x1d0c0bd8b3913f227f40808c97143a0b6c2f342ef88fa2fec42588b116b2034e4658299148a15740bd40cd878204e4286886f060608245fa80d3019a1bfc17740cd8ee20332069c9cd05aa3d7c06987691fe50bbe5c383c103ce0d441a6802b036221bc09c87a50fc60bbc220806b0a422e945d088cb18be05ec1c088b08a43143429042ef909e0bbc4588c5f16ed11065c3886f0a1a11046258521a0ba25d43b4892a88831d0c33c8ab71ac626ac6e7864b0f450f060f38351069a0c0c10481b110de143409c83bd150631ac54089d714862d3455b8ba11ac60f04458884f0702212c0bd806d052a2fd416d8b8717f624ac4778974878321bc09c850d077a2a0c5218a7f05aa082440687f710022a745fd8acd17ea01b40e98a910b1618521cac3c12155079e0f381b102720e544eb852103010e560f385a700fa0fe4015844106962d5c1ca8cf68b4f079c0d8886f0a1a04e42de8a830b4e0ef22dec9d70b79169e0d881e70272169c4fc85bd8a4205ea2d3c1e70272143443782d5060608240d88c970a4205ec4fe8a1d0b4e12d414a850d05b616f417685e7887e24f41e3847c8b7b2fd4610847d1279169e16a826904de074c3b4901a8a43014c14a41e7827214344378303005608240d8848d1ac62adc55d8abd192e31ac6258a1d190a317c1de81e70a4205ec0298cb7009a1576134801b0409079e181886f0a1a1dc40f390488a4301f403f829f0e8a047c59c4441827214340158037088234546b1444190de00ac01b8edb03621d0c18189ab0ac2258c5a4811f123a00f42ae806b08820f04290444190de1434220455d8272143443782d5041205ec4fc89fd192e31ac6258a1d05b60ef44ba8c210fc6115c49e848f1ebd148633c849e860721bc286813901660c0c1de83559506275c0c04303816604e41aa8302893f01ac77042ef88fa2fec17787e3151e235448d43c18b322d2474743578e8626ac4b34355800a04e428680bd192e09a422a81b100560d5c1aa80b3189609bc3b483c110de2f4c54986f703be28540c08c85157a130c14d43c188aa21bc5e98a0f14a6077c1e081ff02f50f0643789fd190a275c248898f157a2d5c6b183c105ea01f4247880f065622c43e08bfb078f1bdc57d43c18fb21f8c4b089750e8626ac78f402b841221bc2868139005606044fc89d7192e31ac5ab83bb077a22dc45a87f7101e200441e8851153a1eac52983c1000a02f41e382f4805708240d8886f0a1a04e402980e101e6127c01588b516b22d344658a4513ba312c82c83bd00862fd4581800714d6289c50783bb0a42105425b84b512ea25e413486cd03bd14861af882712ea25e436684570ed2077c1118268898714f429f8f890956108c547402b81e6014c42687470055127e070820910de143409c84c3093e358c55e8c8518be416445b88b500da1fdc400883d1391130e1dd81db18d601b45a68bf5116e22d43fb8801107a2fea24fc34b01e6038406d820910de143409c84c3093e27e44eb8c9718d62d5c13488b7116a12d4400883d16a5130e07980e101b604e424f89f913ae31ac5ab83bd116e22d441e846e893f41fc681446f8fb2074c0ea8bf51ebe20145fd446d8abe17ea220c7711df510fe0d181a10d0910f630c888901963cea1e3c45504d10f061de83bb139a2d4c02684b504d10e5643788b5109e20ec45b87b70412143409c8053030227ec4fc8be9192e31ac16d83bb077a1f645fd8d09039a305405e876f04d208e422a877e8677014c104886f0a1a04e426e8d5b15722adc55e8d5d18d632141dd83bd02f60d441a7804312161a0c5c6433993b205fa191c8b515ca180a18ec76904450c36534835e85b7085c3b4826e85ab23c475c422988921154102420990de143409c81eb13f2275c64b8c6b16ae0eec1de820904d222d440e8228849b06ac39a82448453115400088b70fb21edc54e8a53101e0bd2104c2090ed21dbc43781390a1a07ac4fc8c6b077a0eec4eb8b5713f62fa44fe8003036212d445b88b50fb21edc40e8b05164a289c533828704460d7c07481ab175e0dfc1bd824b05361aac03a8196841720a41af8ef90bb9082643781390a1a07ac4fc8c6b077a0eec4eb8b571896325c001826f03cf12d44bc88b7116a033438a88270f6e2c945828b8514ce24ac427835e836321bc286876303ce06c40f589f913ae312c5ab897b121a22da0f5c1390302004c82c41e78ec621bc2868139039a0eec54189d714860604058895c839b02cc05e8d47030106c609c850d10de1d8c0d880d3019a07341718007139a283c0f383bb03d622dc5ac88cb148a41fc13882078d92077a0f5c31d100a41643d589d7103a2d5c45a41e7950631ac4eb8b4d20b20c7445b41b18ec621bc286813903620ef45408ba1121a25ea0e6c76310de143409c80cd01a63d7c021804d20b2333413840d388ae115472440cd8fb21f8c45b806592f6312c5a6402b80a6036c0158065051e0a540668253087a23fc01a81cd12ce259435d899d1e1e07aa066c05300ca0a54147848d005600dc07680e101b60844069896712ca1e843cd899d098e08c449d84ff01aa0334416853f0cbe2adc09d86e71989034e108848d0f9a1a4435086b901a60e8c0f58963098e08c4005831307ce04e427d853f156e2af464b8c851a8a09a40f39059015201fc3b3866c83d7) (q (ReplayFast.packedGroup 6 0x11546e2446f97ea29aa221c8ab0781110661083e1802a242a18ec73910b22552186c739049507fe2718392836306c402981390302321455e802b03e622ac0ff8771061a059460883c1014e269a186c1ff027214340d88053030227e464b82db190a2af463589fb15c207cc0158f03135a1dc43b788ab005214341e090af20ce08cc1dd83bd0f6a0d3c1a882e5171a2fec56e8afb0bba1cd42ab85fa83ff04e428681b100a606044fc8c9705b6312c63589fb1aba27f401581f3115600a413782710636084c0ff89ad063a0c341e0906707760d441f043ff85c20eb47fd838887c334941de897b009a0b947fd8e4710ae2e346a980770356155c0cb430d805606c40f981ff06190c7601581b103e607fc4d688ab05fe07fc0d8813900a606044fc8c970a1a0c6c16d8c4b18d607cc01584e909c626b4455850d0782419c69283bb12f2332c1a88b8912550c364d688ab05ff0ffc51041ff827206c4029818113f2325c18d850d04e20b6c6428abd189631ac0f9802b014e0eac29f89a709b2112c8338ccb077625e45c48827125507ce029802b005204e43b18e56836300ac286813903623f8c3b181f3216607fc0c083ab13f2321464b8abd213209c429f800108961b2423f8bb683ff07cc0d8802b0052143409c80ed1fe907ce01581b11fc600a43b1850d027207fc337887f03e606042b989f9190a325c6608b1712ba09c46de87930d921c9c2568e2083e700a406d80f307fa07cc1d18793069631b20ffc1b103fe00ac7f180290ec6143409c830d01420bfc0c083ab13f2321464b8abd162e25741388f890a7e1e4c25686c909061bbc38d868485ff00a407983fd20f60c7411985c10f9e34a20ffc02b1fc600a43b1813910fe0f8417f8dbd0c7a03b407085f116621bf4022890a836300ac45581ff078206c443f87710052143409c83e11b7a18f42e785cb0afa3e546b18dfb156e2af464b8c4b190a11044c58182888321fc3b8802b0a1a04e44d38ceb1a5601d42818d7c87c321fc3b8802b0052143409c8af115da232c52289dd18fa2e840c1818104e20ef47c48f2301da03840208f5e878326b419dc403144107fe0d8887f0ee200ac014850d03fe01f414741ff827241640ed89f9039a325c6358cc104de09c40a383bd1b7a18f425a82e50b961b4c79a41b18056143414a81b107da2af46428029027205940798442836300ac0d889a7052a143409c828f1ac62adc55e8c6b190a07fc45580290b8a01ac0bd820901b60ff44ff907b0596217c6fc8c2e83ff1434015829503620a3c1f089a7005204e42cc8595001e02b40ff806b0412380a0ffc50d1ac62adc64b8ab91aba00ac0148139063a03cc42c820909a601d40368b03144e07fc177431d8b32165c1fe907b1eaa3ec2186c0291ac62adc55e8c6b190a060c0c080f307fa41ec42f8233077a0b2c16f8e86836300ac14a88ab0052143409c828f036242cc60880f309be0eaa0d8c28f005600a428681390e8e0c0c55e8c85061a01f40bd80f303610c364558029182203cc0bd806b11561e8c2e286512151082607984df15d1079e67181b18146361a066c8f10ede25ea015c86f0a1a04e406683bb18d62d34015880d116d00ae0d8850d027221bc06683bb18d62adc54189d7061a06c4015820903ce01ac1ca42098a1a04e443780cd077631ac5a68a8315de275c1048b2702f2380445a90590302200405a881b1eb9079e286813910de03341dd8c6b169a2a0c57789d70412069c0f39025164e380482c86df1eb9079e437850d027203341dd8c6b156e2a0c4eb81b103ce01ac186c17b00a60c0a0f3c86f0a1a04e406683bb18d606c455b81e706070a54178cd63051d079e286813910de03341dd8a7d1aba00ac0d8805303ce1d0c42784e9071d079e286813910de03341dd805303ce06c40158a8313ae0c0c71786791b9e2ce43258e931d8e239414541e7836200ac33c859511223a6c6e741a79002212c45840cd805606c409c80cd034e2034407867901423e542e3857d0ac60bc40f389f9198238047ee430383620cec14d42f1834e203401581b1019a19e440780a10b8e158c7ca8303041221bc28681391216010c02083bd1506290c5488fdc834f0c0c015820910de04e40d3834d05e23a8445b865716b227bc465818100a603fa178c1a7095612d420980cd060608240d8886f0a1a04e4178831d156e0c3218ec50d192e31ac137876f142d0bc609c82f103ce321455e830d8a7a0a6a0f3c13903cd0bc6485804300823fba0d3c0cd060606c4437850d02720bc41de8c6b169a2adc458881d034d0bc60668303041206c4437850d02720bc40218b03000e289c50788b716b22d344658a451896060402982ef17a63d2a178c139116e2d6446581e782f6014c14741a7851e0a6c781830d0bb1034e3a28b38819b0c0c104886f03ce0d341a883c101a6033403e848f171a4024425849116a222c2069c1390a1a21bc16a82090fee20042378bfb0f5632fc5fa806d05da332c24380d3174a069c50f8a19190a325c29041a7890e08140d3890d15f61da44bd42ef84d20c7413840cd8782079c1a8834d060621bc2868139019a01b402682f105de32fc2208b5911962914290c17b04d209c4029831c88830f0406682ed10de3a84036803d03ce0d3409c850d05aa0c0c015820903622c9c458884f0702) (ReplayFast.packedGroup 6 0xbbc0e681a50ee206ba10dc1390a1a06c41d081d883bb06c40ec808105de0a3a0e6c3a1135906960d281b103b2020401580290272060c6428abd13f231ac64b89fb15c22fa4177850d039a0a3c02982db041229ac0ee821b000a311c17182b518f6104c25584b51581077614786730a1a1dbc138831b03ba2a3c19d835505fd086e2868029051e082453582db0ce6086c15a824d042a2a3c19d829b06ab11fc29b433b89b20a6a126c26903be35ac507824d000d0ad620a82e118f5086e28682db0006084c13787510f460a6c38c8249048a1364672420985b608242d38afb04261cd4354824484131dbc364827083e71c643d1419783ae074c04080ed0aaa086c5fd82b503fa065a0e6c6ff036106960d881d9010200ac0148139030627e46608c6b192e27f4286877110fe2a440a38dbd0c7a09bc0ed81cd1a4a172c2e6857f096a307c1af8a6714222a5420b8b0303be069415980ed032d06be43f808101e605fc69f8a3113f627e44fe88cb0b9e172c2e685830afe16046ae8ae118d6330460f8af91a4a3fec0d7880b10ae391c5d98aa10e32233c4a58966835f33c44dc87ab032e06bc66541d983b21be40d841cd827207340708355077507660f981b103b201fc14741f383620764038807f00f200ac286813900a607cc0c089fb13f232145f48ae1192e31ac6608abd05b60cec137827104262fd452c844b04120dfa225c87f0c7a0ef42c0845505e90dfe01581b10272014c0c08c85157a07cc0ec807f0a1a176401581f30362076403880790272014c0c089f9192e143403f89fb17d22b846428abd05b60cec138837f03ba414c2f3437f80a600ac01481b1027206044fd8be9049627e464b850d04de084c16d8ae100e201fc03c8ead147606b430185fb1036413219dc0290ede1dc42ec82090492084c51d89cd0c0617ec56f858a84130a6c05384dd134e338a0ecc02b005206c428681390412014c0f9818313f627e45f48c9705b6076420a8413042a0c6c3b786ff1582133414d430390ea3fb2103c735034609120ecc1390a1a082401580290362060c4fc8c9705b627f463589fb15c207cc029833b09860764103876f06fe09a40ea8303151d0dfe3b787510ce600a4286821304b6169c547837f0896154c51d82ed0c2a0ef42c3887517f5112e01485bd0c050dfe01487190e72269c3d1420784de09c410981d503ae169c54741d9805608240f984c3067604e428680290362060c4fc8c9705b6321455e8c6b13f62b845f48053040e0dfc13782710426112c0ee81d908aa169c60f83bd076a29ac43a887b06be2fec42b86030476179e29b829a86ff00a4103850d05b61dbc2ec85e704b611541248245076a2dfc30185fb06fe082e060820a8bcf00a4103850d05b609a410985e70bfe180c2a88a3b050e0bb456d83bd10ea17722f3c0290426169c53585bd14762dfc176824b076a0dfc63d45bd805217ec40d85bc8bb300a439c89a70536427467145bd8bba2b643798a948b4f2b7457d87350aa2180c2fd858b90361772103c50d05b62a3c6658d0515ba285453482070ede2bec39a85510c0617ec40d85dd000a084c5f842078a1a0b6c13782710426081c1de8c7b10ea21ec2ee87ab0a43154c42b85fc840f013410344c3827214340d8818313f2325c635887f15220ef437f845509850cee0d8841106761bfc261433b8a1a00ac10481f30272060c6428abd0b16338c290833b08060f022c5c9ad090614fa290c02b041207cc20884c30272060c6428abd0a1a14841e0909d0805148647689ac898706c409c818313f233046358c970a1a1dc443f8a910c7a0ef4027858105ea15fc64643c18ce6288219dc48109ae14da10dc21b06071bd457d421b84361c243898bf50aaa17ea177c02b005206c409c8183190a2af44fc8c970a1a3f8c3b18b3112ba14fc29e82710dda1b8c38d84ad0846112c342420983621be417780010b1621ec43a8521005606c409c8183190a2af42868673067600a40c18c85157a232c4d389ad0a7e14f47c482090906133c6658d050f56416c5258553100e234415f8aa085df148401581390306321455e89f918d6325c28682ef076a0f0418181cd069e02f43b1876f19c609a426189ac86070bbc09c850d0306321455e85a70ec60c0a2d3c3c10272143401581b1030627e463583b50b1621d42908c85157a325c13786f9096a19cc2d3833b851e358c19d45a78052269c4d6853f0412120c69e43c1836204e40c18c8511e627ac2bc42ef8b1621ec290802b005206c409c818313f2325c28685bd0b4e105422a83c105de03b437845a78dd2169c17a876914b209c450a88848b7b0eb443d802b005206c409c818313f203842de83c10dd2169a1e0c02b0272060c4fc8c970a1a115422482710ec619cc6a483c08b7b174410d89bc8b1714840158029036204e40c18c85157a27f456a89f9189631ac64b850d03b60ef42c58005039a0d3c05e87630ede338c13489ad08aa130e2618d631f41162e2c5876f0ed216f413486f318f116f60268c1f0aba11542d3c2f514a61bcc549458b84de09c425a858b144e088c38a89788b17013422a8a5516060bd42aa855d8fb21f942d94557896a1c4c4148fad044514860158029036204e40c189f9198231ac64b850d0ee221fc5488dbd0c7a09bc0ed83bd0b9e172c2c18581096a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c44568cc10c7618f4362869b19960ab475f88050ff634d2456ca6f169a12643fd8d30910b05243b080fb04e228f45208c971aba317c5408ab710fe21444388d3107260c641de487f9e223f8a403c14901f61cbc12c8197077a21f44388fe30d920ac442b880707251b2659286c9050d065e07d872f14fa31ac5f48d5d156e092c36481fd0d362bec506819719123cdc428839290f70d4443b8915076921de2e688770c7521d623984f50a6d202e1258249044a318451381ad1529201e53b8d5d146e315455c853d1f4e15023ffc365021630ba1b9c37307b90b4616883448feb136470d47cd98a222da3dbc8b718a214fa199ccef06660f923ccc4771f8d1dfe0c08185007e39ba2d3c763163a2c5c4658c5f0dbe1d043d08bfb0b4e1dfc07781330de2060c27f806d05191dfe2d380eb1ed11d0643383a08de3291446581330306010413845a78dfa169c0c0818503b200fc09686e780ee2fd22d3c763004e13fc37886e716262c7458b8b111aba232c63e8c5f189606047c4853d0dbe04b426584d71a0a332c5348fd906c2005c1c6884b0b4e1eac37ac867116d1b9e37884ff0dfa1d8c75986e50dde1bd4373818118be00fc36f87410a7e2adc64b8c4b0efe2bec3cc897b10ce2fec3d0c84b1ef51e6636f890d1aa6212c45c477f8dbe1bbc3b187070e1225e44bb8867121a23cc45c903b20a91d063738c5f0dbe13fc23b8919122222e445b884b10ce2fec50a8afb03be1c1c3848977200a09b2373c4ff17421b9a37ac4ff13f2321462586e7957a3e2429e853f0996135c48886e7151d1bc627f8763030a35246cb89f9190a11dc24184cb18962c5c5478eb30dca1bbc48886e795f61c1c4bb46e39676197c2cc81010b791af609d886d0d77278477f46ab9fc60692348c7050e260912331c13300da05f2320c3ef1e0a003c06283a28bcf0b1c16585170c8117660c0818500ea3f622dec66502c21924597800e8a43203403f824c83ef0e341c784290585076614d828d1fc60764398849d03ee213c274852116262c745f48d5d1892232c124824b07263cb40c08213085e00840998ca48a4313a4595884f0e620cec29086e50dde0a1c19c81811fb2097c00b82490aaf301c1c94339909e27ec4eb8c4916ae0ce445c449d9c0e32144eb8b1716ae0cec37286ef15f60dfc423883b1db20e845fd41f78aae0fe424e81f70aae0fe426445578536155c37c8e5e8aaf0b2c14d81d91fc61ecc16483f9093a396c0078a25058e145c16583f90a9a26bc77a80c51bc507de04a834883b307dc1fc828d053612742ab87190e5e16f40ec899f0a9a258c28a82c71cce0e7c0858de48b7b07dc14d828d0aae1cbc1fc8ecf1f39155e0fb829b093a155c2de8eb3111e2c744658c81030204ac2ec85e7058e0b2c320c89b195d179e1fc83488bb30fe469985168b7b267c7dc455783ee0fe414d849d03b2267c2a685150df20b1c050834883ef0a6c7f1828d03ee0fbc7038c8513ae2c5c5ab86e50aae1e4c3ab86ef0895155e395871f089507de14d8fe3051a12742ab8b13163a2b844658e07190206140c08e5b00d604b409983470692319c0fb45a7915a1fdc4bd85a38f5623cc665459386c2162e53687aa83ef1be40fb890b10a21cbc00c86028aaf0a6c7f1828d093a1b9437c86ef111e38d41a4858b0f261c7c3978afb0aae009c72d8c6703ee04ec4368c811446275c40087f716ae1b7c5fd41f7911e1be43328e830aea264c2ca8563039e07da2abc29b051a3f8c2c587930e3e1bbc372849d0aad162e14d86ef1fc61b9424e87630eae155e2ab8ed513ae2d5c22545878f261bbc38f82868aaf12747038ed4856b275c5ab86df1172212c15a45518012003409145218e621e4a261c2130bb511fe50581b488973aac1438afb06fe212c76c83f5964a0e863fb88b686ff22e445a88011db10cee38e9070867313a4398891312ad0c564068ad117ea15542d986e90b250bbe5f4824a856b32144eb8b1716ae3acc45b871f0e561b944338bf6849b3ba40c2421b82760ce45ee420990c22fea0bfc0ed00ee05fa101c66d0b2a17120d2c9ad034907763a0869e83b7276445a41cd8bda1a7a0d8c5fd0bfe1aac2af41af901e32441f641a587ea22ac510419786aa14dc2398a8e804f04e4286802b03620764040818305de27e463581cd034a086c0d78673032e009c0ee8d24832f19cc0ee8d22804f00ac0d881d901020bbc0d78673043604e428681cd034a009c1a781dd03b5009e01581b103b2020417781af0ce600a409c850d039a0694079818313f231ac4fd8ae1032e1d443b78769004e148410181f30bf5009e0cb87690ede1d4401581b103b2020417781af0ce6086c01481390a1a07340d280f3030627f456a849113f231ac4fd85c90412080c01387ff215e217c0ed83510b461772013c0271ddd080e2aa855119e22bec18140278b6615f432c885f05360ef46788203062a009a104c0290f6a202c2a982331bae16ca0cbc02b0362076404082ef035e19cc10d819703bb217c85741978a1a04e40d881d9010200ac014818313f2325c138826f035e0bbc0e681a501e627f463589fb15c22fa40ed83bd06a20b8c1728ffb049a14846788bfb032e08240ee424d95c22fa438985570bba082456c8a8f17f62c0c2a981a9004d06be0158029027214340d881d90102) (q (ReplayFast.packedGroup 6 0x21bc45a8b4f16b22d5c57088cb18aa180c0c281810f260064352875b175d31b67bb85c098b740f44ab4c5795c23124301894f11a2157a629c9fb190a275c5708b1716ae17fc3c9837f0e16314637286ef15f531363af8cd11b09311e2e585cf17e52166078884d1f79213e43788b6862721644278028823b0474189446f88de0d8260fc5dd182b0b0c5248ad8980f203c7804aff8e0231dc57f4bf189a209241258217087d0dee33687a286f30de41bd860297c70d3427783ba97a70b943fe832897a321142e685fe97931db45dec76715f52ede3a987928147028c1fe4baf9f560a1a5d1cc67083d2e7660d8dbf06860d9452d4129879e0bec61780db055a377a092c125001604a25c6c4e11fd50eb626f83ac81b3003406c479580a61e52371c6650dc510f6332843c97031dac8134b7f983623120bfc17f212d2df63338d7092fb266c4be4b6d8e4a3a625b5c3fd1ead190e3218e9a96c3264c77245bd80c216f25aac4fb216526b685289ac8217042c5c04b53872e3e8a5a0c00d208d0426084877c967f267c76b464b8cce192a59bc6791de118263048b54863b13a418e4b3182763802284c86f20cd028e0518c1a840314241004b2d80fa3a1a595c6f91fa52c2e407905e95f3203c690405f8ebe017a574c13d20412b8e09e8fc495af13fc5b64ac189be359a554c05319012a967f190ae806f00dc0144aa19146408a263c8a31b3d110e5a08028839f3f8c2214035806a073a118c4c704612a4626d8c5a95070d946774a8185be275643789d494ff1cbc7a64a7d89fa32b253bc84d116929be27f8a5590da1eda521c83d1d5128fe27d853e947b24b451dcb25170928c641d8b371169285e3fd8869116d284627d814904e1283e125824701620892505ccc3199527fe02b853c93d70fec33b8f5693c313ec0a488710ec20ef45418c6b1486315455b90490f2608ec29e49d590be21b472281c493a7387460384d08633214439784dd0631271e039814303a60b8c12844e389c60ab60d0824a83ff0ab40ff49b99996341434d86910ba2274a35ccd430d72259a4d7c3eb1a4d1b3e3678c9c8dab211c36a498390ca20ec458498191ba0b145278b60875b12244278d6515722aec55e8d5d0922317c1c7832911620d2c16f83ad03891b3e367826e92ff23447fc895112d71c1c49648039ebe0ed2351c8030d4525763f983428da7045c369495980522eac6a1493d909e137c62988b08097014402583bc922b13f461a48ff877a0eec1728f78915b085c3838248910b056c1f5819a90f71d0c22d487589f630d2402c2f7139e1eaa335c32906560b9421780211ca519565858772845b19540c386f90459195637f822c8ca33144458464980aa016c14544bf87e20d0a116c66b045a12fc32485990caa1944762861f039a18723a7c80f091e313445846ed904e24b2324c66b0dda055c70686488ddb30b472a46538ff63892324c4bf0cd60a2c7e99034897f19ac329422d8cd6194c11686490cd619742cc8ec50c3d08b6324866b100a21d4376874e81b3036411684bf083a0c3c1f248758c9219ac32f86538bbe1784044859e8c9319ac0ab8c2d0222159c2e086530c921a3a403c8db0151201633581111d8a183c0ab8da88ff321944358cf28f77085c84747b9842e1c7c12446ed8ac6182c34f85950cb907362b1860b03991b1e734865c8d471fe45fd44238ec613fc43688b516b22d345ab8c7d1896315429e853f19b225e47598423089a1b1c38384af0d451b4e1fd819a8d471a8c34246c9916a22dc5a2883b0ff61eaa362c8dd15f62d7a18fc4df0e5a315a18cc0fb0632092c51a8be915c629d462f8ab90c0617fc1c9838f116a22e429e85410f8e20a421284b10faa13dc679431981f60c6420a84f70d8a14f455c8abd17d235745708c5f04920e4c1c786030bfe22d410b821310461f1c7fb85dd15ba3b6218cc0fb06322b9c5708a3914f22d3c2688393071e22d445c842f10461eec3ea8cf2863303ec30185ff0d62008c18c853d0a8213c42138ccb200612241ff83931aba2d3c45a88b910421ee43ea87aa86332ae455d8abd17d235742488c5f09a20e4c1c788b907fe20a418c83210ff60c7c83746c581f6104427b853d15722adc55e8be91aba2b8464b8c5f04920e4c30185ff116a084c01086b10c5218b475d8c9f19490ffe011842f0f8e3d921aacc7d15cd065e0a4876101f61cbc0cb850709f6140479b885110e222b4660863b0b961b14354824b146a2b8c3528602832f221439780fb0ec205247358217042a0ffc0cb8f1b0e5e03ec1ff88050ec205247358213042a0d541718ffb05ca1b4c10b86c910ae0e4c6ae8ab910fd0ffe1aa82e305ca201439780fb0ec205247358213042a1a54354824b145e28d46608a7510ee12641ff88570c7a1bb44df4355900a1b4c7f1872f01f61d840a48e6b042e085443d88070d52092c5178a3517d231ac53a8ab9077a0d5443e8d050932215c59248058da63f8c39780fb0ec205247358217042a0b8443a887b15722adc5f48c97049609c435488068da71cbc07d8761029239ac1098217042a214443886d305c20ef453e8a8317d22b84521824b0c0609c435881968da721c4428814901f622b464b8c6b198209c40a383bd10ee18f47fd82e50da63afc4088805137d1b160a4876101f6141c27d8f3710a2) (ReplayFast.packedGroup 6 0x39be5f48ae1049217ec38982249ccf25e43ed897688e711cc29f4a798df222846c348438e5a0c4c26f80f3030200fc2128ae7163a064c2ff86230d4a00643618d1a884b00fc53c8c7d07260e3c2a0853d084a005c05c88429cbf04ac0c0815a8faf04c4002863b0c7a175405a8a9303022b344eb859116ae1f5a637c53f195a2adc3838c6e9caf04f474e8b2692bb13f46558d8480130024164895d1f6112964388761029213ec51f8cad094a2ada72ac86d1fa9394e07690829c930bec04783468bcb218c2f247d78fae22da723c8710775391623a8f869c732a2455685109c6b14ac6574e258dba09da710c10f161e0bec1cc83da9c37027c33e8f3d0da5380e66e8185030201d46ffc13117e937ee26784db19951b263d588690d9137964fa80fd19ba27323eac8b9116a1f546f24df985923d6a66ec06d19b937de4348de590c62c926ebcae10bfe17e46eb8de195c231242fc87c3129d375e076855e9b9f133c8434dc79aea1eca6e2c41509f236fe49589749a4b349429e8fa50a8136a61f38de09b3f0f9c5e7889a89d732a42754b3f88320c3c6ba422786ca089a590cb2101da038459f4d938e321e4a1b6c3a31a4e0db445f4d8b8b8a34a62e385971a52231a6bec89b03891fee3fd83290fbe22da236cb2515360a1c562870b08d935c63fd886b116d351e4248f409a7f33bc0e286610fe6405a69ec3eb1b9134a611988950f9e3ec2692c4751f8d03e607c8f1c9a472ae455e8ae1190a180c2fe81810e3602ec5f94d1b81761c2c5f94d0389fa1eda08ec3a3023a0e7a67bc1ef0dc11fc65648afb0fe2157a63ac72f18e9339607988510499336e436875f1885176e05a85da97f321a44318bfa97b3364c5ac4bb385960b2416385171136179c1e68640820f041c1fc836502c2179c6174bab8ea61c743c94b479642037c0758b3f9f56328c0368182964306140c080751f552c1e3af862295df01c403c8c46956701c46fb4a9f8efe34124cfc73904960ffc3014997901e22e23f8c19f0d210c4623587f10621235e37e809a91070ef425883b88eaf2bb462f863b116a17245d5861e8e932bbc5ab45018a022fe214bc5cb0ece18ea04dc09b052d1cae6248ae11aba13a4189873901f60e3c2ff8bd1063a030425b85cb125a0a0e14183608e231db468d46c7904a1c445fb455b962e2bb431e438381820d7a15ac84711d10a6e407892b17062c0c5828a9511ae156c54f428d86be0a0e5368b8883b323bc4798a8f15a22ecc2c8409b87060ad4141829b1fc60a3402981d9101e1be423d88b9116e026c423883b10be0c4c426850f163a232c5328aa903020614099812d00ee34244e68a4d17f61d04590450f8f261d842d2849d99ca2d2223dcb5916ae232c62a8d3b1a61026e141829b051a014c0ec8fe3056a1be41c1809b0f262c744658aa9093a11ec2d38d2888f70a0c14d828d00a607647f182b50df2026c3c98b1d11962aa424e86650302061403b806b025a04ac5898be9217a203c45b885f0706147c4cf89970d421d242b18b330856186410b86450dca11ea24ec283051a014c14d8fe303b20ad404d8793163a232c0c0818500ee3424095880f116e217c45c88170706214442483e917f61d0428f899f19de38e42a6409b85060a6c7f1828d00a6076440788b710be22e41c187510ec21d5c3ae87630a3e267c6978931013611ec42883e90a9911ee37c847b19ee1a847ee447b901e22dc5d388b9102e0a1c5a388830fa61ecc37c8cf70b2a30dc7f44383856a0a0c14d8fe3051a014c0ec8e07190a275c58b8b57093a203c37c86e50f2634c445c8b27116e1d443ab86ef102e217c435844b164a21243328d250b4a1964330860d20290c9e1a8886507750ad614d86e505360a34398832705063f8c02981d90e3e1cac38c82871a760e0c1f482b50a3e267c59f854c87070a6c141828d00a607647f1871f0e560a1c407838311721cc419388b7102e1cbc583885d0df21ed442f8719004e340c5938b3f12ce19946928bd908f602345a48bd488f7199459986c70b82083c34f805d0f062f5a193c28305363f8c146805303b2203c38f872b070622e466d832687072d644658d3b21410c9e141829b1fc60a3402981d9101e1cac38f86e5050e34ec4eb8b57116e0a0c14d828d00a607647f1871f0e561b941438d3b13fa12444fd8be9109620fc5928ed3141a203c43387df0f22143c242832706520e0c644847b1a45143e141829b051a014c0ec871f0e560a1c69d89f9192e3b4c559807700de3f644e6850f0426114269dc181030a01dc7ec4d318dca1e4c3ab8ffc856b203c4eb8b57190a2c5c02982b51dd63acc39786f91a5333dc692c5950b322d247584d239996348610a82429a1304cc0968bf4964340745904d03804e014c7f1849d133d196e332865a99ef19944078097130e217c78985c4930f19944c3800f02ce1b1a672c08d19c933ae45b885f07463c146ef4ce58b3219942e2473b952a1cea66dc6e508950c260378308999b0f8c06783dc998b158c30d4cc389aa139c4a48d0508f623cc48d4adf8852092a4fbcadf0bb9052e00389cd17ea27dc3d58ed910d2052a64ec15d19230d941ed4c8d81ba3f0a012c02501d60e4a539cbe915c2312412586031e5a255c2198a72990341848004c79830242047d54c77904a24aa5d7c72f01e2))) (q (ReplayFast.packedGroup 6 0x6b43a288db030e201c043809f13620c4c52bc48d101a324a516c0a709fe1dc44368b99156d201e0d6868107e2061c3a1822d0e8a236c38c819b025624040088d27062612fc1ec83d512de029c27f877115722adc5f48c49192e038c4ab8da104e2201c75d496f8f3e1d0c44887190ae224742468955187e15020d6c7450e86236c0d68a35190a2fa455c85a10136014c4488cfb00a60614554806b152916863a280530e86029c0c08185155204b485b806b097a1dfc7c241ad8e8a014c3a188db11221b0438c8c5b0492092c6bd896f035706ac1438afb035a09747ec80151b2d06b60c083ab190a13dc55e8f6b151d06ae3a287430e32014c1248a57189200a46bd824b18b6224436081ad03461acc0d5895712a620ec2d08a2d125a04cc5c1841709ee0eaa2d0c74300521c643a280530492295c624824b0d66255c41d82130e7a22440538573157a40d46428c5f030a199c014806b152a2acc35188b71cbe168254ac6670b2a12f42e085651135295e02989fb157230d412e8180941f228c25e496f91b6014c12482131af6092c62d809b1212068c099806d050e2bec5348b871d7a05ec4fd8d5d18920c4c1c7895506c240cc37649098492092c6bd8f2891b713a427083e9191505c602980270dee2d3c5ac8b5117d21c5c4658299131e316c1438ea914ae3f640248171033e08a44b04731891e2424458903911b60ca42488abb0e61236e247831311b62e945cb8b790dee0a2469684e115722aec7a78be9092224fc46a80ab06560b145238a9b11de0ba44ba84f3195124265ac88db98fa1cc669682888d53199430f46a78cca3852219c6df0e821e843d542bf90c2219c59241e58a5e09e40f28f0a84c30fac043836513620cc40e241b58e1e318200dc7310a822afc62a87930d861bf455e8c5f190a2ae46248be909da006c12382490d5203a40788029146209843aa870d12a625543de8433036a400c50284ef15360afc3ef87d9116d098654a8c9b16ca2e0c209895312de24b200dc6c304c21c3c2598909003603743538a0f18c225bc513895311b62a52484c181016e202a023c7310a822afc62a87930d862af462f8c85157231245f48411082a011c27684f509f2113c15f870f0d4e06041258185016e00fc29446a781e2006c0148a0f1462289c13d8a9517121a9c6fe42bf8e62150455f8c550f261b0c3a886fd157a317c55d8491157231245f4824704921aa406d80e901e203bc0da8c9b005228243a9870d1496228c4a982bf0a6a1be44898d2f0cca2ca419288330bc20bce050859e808f105420887310a822afc62a87930d861bf455e8c5f190a2ae46248be9156e3ae412382490d5203a407880dd036a326c0148ca514121c34518895312aa1ef44848b2505e6278c020804703053ae655e8c851d72037405b81809d731cc455f8c550f261c3c3618225144e1bbc54a42bf857e2d141624eaf909221441624ead8dee0a1a755c2e300e60ca2754c07d00a605ea73bc26f04d2075c3b94bed933a24bc5f68467120938ae715809b10e221bc73f88d7053a01f4029813902f627f424889f9192e27ec5f4886b10ca123c40786f70dd60ca419583b105c639dc392821704d207f41224e778caa3cc45cd4e2b81361bfc7158e7f11ae0a7404d88710cda21bc3be885f06f616541018e771c790a8604d82a11cfd38ae04d886f0dfa269262dc4d5187708541244b6b9db22194684812f026a052a373c181030a04bc09a86e686f72f7c1bd4a7997d235741218393033e0b0a505c4e10e7230d442690ac92db1db431d48bf862603ec39c8be91aba3124125824907260c744ab87150d66220461d8c88911f0c4c70e8f510891113625a80bd18c1082e01480f306261cb426f8e9b0dfa38ac10584df062627ec6428d5d18922af458b84d312ae255429e87930d4e1c3422386c30d09082e7098181026a122c37c89171216005c62d418f8dfa082c0c7809b09160ff4238906c8893133c7e6420b831e026c74d84fd0416133c224844d1639149e7518e5308d706040c2812f15651136465848b08ee0ff45478d0514d22dac09e812f1f56361c076877e8893026c583848b07fa29e2105c09b09fa1cb474d904b0a7a2ae455b8abf15c231246358c4b18aa1e4c3618755041611243778d168893245c4a9418f81361cb474d818f1d5222fc450846a84171b0c20a8449089a149c48f896d077a0edc097813504160d7c5338a9516061a9407685fa8a4f254c4aa89750d4e1ef4420907888d71e4c361875108e2122c23b86f90dde223c48b83fd068e0d2416382cb0a4e0a44755853d157231244a9891d0e1a266434d846b14153aae2778ccb1e2e41ea45fc09b1d362c744658c7d0a7a13bc27a84fd1a0a122c45f818101e209e245fc3fd08e204ac09e812f1f561e24612801101da1dfc050866f0b8a16b41a48597117d3aa604d818f1177138413c418f8e5a3a6c00f84fb027211dc45d84cf1bf62a3c6828a69031e2c745b5c8cb13ba060c0c080ed01c22fd40218c7a831f0cec372818e917704e42388d5b157a2afc6428c5503061e4c45d806b0ec22daa750c3e71cb63e32714c31301e638a274dc4831d353a76164800e98b71cb418980f318b60e4a74dc48701353a6607881809c530e4c71481809d2b1e646fd8e938a7a15042798e8f8906332a743c5830b65) (q (ReplayFast.packedGroup 6 0x34145448b25155a23bc288473d919631f42358f628e6322dc45c85e510d2211c5fd446b9d46323423546bd8d7a22d205ec0bd14551af63408b588d7302dc0a546a787ce3f246fc8d268d03232c21281808c9f1c2c2ed464187ce0d1a305c1c904fd11ce27e886f08e50e1e6428c5f030a0e1c45c45a1892a126c20f41ab82d2367c0d543a587ce396a1c2c86510d61eaa0d5c3e71a9e3f22024c43903560da402480a5091600a440880811efa150401b8abb157a124462f832b070a22e20d5c369014a122c0148811035608b453781ab014a1be434080490e8626744db84dd074a045c35c41ab86d20124052848b00522044040838b16b222dc45c8817035606146a489fd09ee13c4248832b0ff610a43e08cf286d31bfc057c6f90509012621c80a500520124270882e80ab04ec4318869030601543d540498102122c4088f7d1ace2aec55e8491190a317c19583291a0e265c5a287fb003a012405783688b132c8c42e43a5845a137408b89631a86187c4978b3d0bd6035c1d2452189fe21b4239c7cd0a790e2e4658c7d030a098401b84d709963a9c68242d7895a1c24342426189ee11ca0d5c387006d06664378d02817302e4057838e82a303ac68440a58dfe026a02ac9d716ae2d12016c74500a603641558743112200a40cc81ab101e0e2c052879f197a27ec6ae802d00aa0c4c274839280ab0b2c16382c91dee0982016c0d90e8a014c01481ab101e0e2c052880d0cf21d0c155819901360544016805484c3145c6068ef3163209820d5c09b01b20aac3a282d700fa123c0d5832b0cce298c4eb8aa885af00a43a2805301b20e2c052821b134a1e7416b40a58cce02921c5c09b112201ac03f8a9500521d0c04d879f00da1d1406c82ab00a6066444886c10e322aa44fd8be9121213a47488ab5058e3a0216bc1ab0e8a014c3a188910052029410d824d1b62147c189885f05960b1c1648b19195e09866e68640814b1d14155873d0e8640d4052816702560584007817b059227ec18984e91ee106ae3a2805301360aac39e807d091e0cac53189d7197a3aa481a812b0149066604d83e907de0c4c274807d101e123c538415180a621b45548edb13f23304598857d0b89029604d82ab0e8600a4052807f0a4233ec406831313fa179c248848f0655029644885ed0c161a9a02ac09b005221b435e8db31db63bdc1638a5b0a2e3242016c0d9005a01ac3a28053013622443608743005204ac02a817b001e02944fd89f913ae02b40b080cf17d233045ab886d166205e42f28741056a26fc74880011af6162201cc74301b2224436087450e3200a40d5822d030e00e427f8771014e28b44368ab9156e2aec6248c4b12f2248c2708e7d05561134423893f091a355468088f303462c944e88d0480731d143a1889101b206ac0c384e1055600a43bc879f04c200e40cc81510f9e295c2e341518f3e22443a2874309c21c640148c0d12de2c6427687b3186a2ae46ae8c49071625541a5891d107205443058a570b8106663cf87450e8613840cc82d70e8a1d0c270802914ae027a130c31300730fac01c819b05ae0b2c606826085af359432785a0807308b448082d705a600e4606852b0c3a34bc4198bca8b430aac0358b0b032906ae3a2874309c206ac51a8be9190a2ae42d041ab8e8a014c3a184e111221b0438c8c5b1af609240d5824a8ae320347f28b591171122633189088903217c4368fa90cbd1136270848d1a5a2ae455e8c4918be255c6d08f2d11a20a1c10682bf089911d63288d64835b21b40ed8aa881b303640d68288889b1fdc45841ad8e861cf406c8e230e8a236c4488719035a15c4077828508ce05a424485411aca11d4240844d13f633ec398448981b21d143a188db035a15c423381690e32224439e8e23050a03bc55c8abb157a2fa46248491190a317c0558cfb09121cc62ca865b0e6115c606c8285035a1d0c3a288db0e3215c455c8abb157a2fa46248491190a317c05589af0912201a398ca5b1529122601481ad0e8603643a288db0e3201f4244873119f620446838a31168a037445b83290092052a398c07d02d2199c39e8e2311221b043a187450e3200a42ca8661098e203c42f889b0f6a1cc24d7c8db005215c455c8be901562af462f8c85189228c44038549168a03746f286c8900f0f9c693457191b63562233c0290e86224436087450e320c4c07782850a92119c2a08c3508ea1204276844d13f62d3c70188b51a4a217c4b7444d86262fa46ae8c4904920e3c4aa87150899119e077831315722af45f48c49190a09241258955204a33740c28cfb0e2a11020d6cbe101b306b406c829c8787147c4d2857081b306b434087450e86236c44887190052201c59489af062603643cf81871aca2ae455e8c4918be25544ab8c39078624744678c8b033205442e043c380521d0c1898c390f3e1594606860b11221d0c38c8187163235944b787b315720f0c6248e41107103663a181ad100e1c644488745165226bc18980290d02236c0c38d6515722af46248c5f12aa255c48e88cf187230fc0a7879f08ce182c2b28c0d163203641b887b288cf00343bc861d01ae322c0e28b1908ce0c3a645c7d1181930fe1168681112202245b285c10c3a1e7c0a888990bd52d9604485671202066a594c029045a26bc43684ff101e24f2403c0290e86) (ReplayFast.packedGroup 6 0xbd437783668f0700a404d868f015a1e0c095815d10e2236c31c8af1198231f45a6852d116e2464377854115f62f9c13c4783815a00a404d868f14561e0c09e88db164718e45788cc118fa2d3429688b712321bbc2a08afb0d362f9c6fd874c91b704f402487bf16b2232c4ee8d850306004c377890b18e2010c41483b88f7f00a445b88b50fee20043df40cf80521a3c3c98b1715da033c58c8ea10936236a58cc871027a18f2585cb0b1c692b6e4388b0b1889033e0148adb0256033c31e887107ce0e8a56dc02915b604ec31e88710f070f9c3c1836e95b728ac31e813d07ce14bc5414a2b90e20f9c6e4423b8dfa2b6c347802910da1d7c2be80490136028451586d3050204ac82781531c022bc46608aed148a31f45888ba11a261e4c66c823b122214ea515cadb0d1e1d7c2be802914562c64660861f1622364a515cadb0afa1a3c014886d0ebe28ac30f4adb8dfa012433e85b50d1e00a43af857d15b62c646608b110f261c643104b1990da2cc431e812b027a3f24585c49b1d412b6e024867d0b6a15f4347802910da1d7c3108a2b8e321e4c58b8aed166218f4095813d07ce3f243c1c2c70ffd1a3e02486650d1e2d242cc86fd011a1712347c0490d1e1e0c84288968f07012433281cd0bc2191c2e2804915b51a3e51588190bc2177c3478b0b009219942b185670aca1a7c00787b30f0623e4330805d0dc12c2e51588190bc20124332904295b71bf42514aad8fb63ad2515c68f00921994515468f8d1e2064014822d155a00ac37e8096955b01243328889009219942b185671eea37c433048198bc2177c02488188d1f00a411680490cca1a3c30e85630ace3dd40158d7300923f7254acb35112d28ae34787830d3e27fe2b1861c93db2d244e8c0490cca178a4d7c0490cca368a0e6c0490cca08b4354861d0ac6159c2b2889b004e3dd46f881cc92df1e0c3a58cc50d3d167e02486650bbe178452d859e92d7004c07f493f80923a2212dc4e1009219f411687510ece1db43d18719121202cc65d8c21002640c412d82048aef15dc29e4749964e1d2431c489d8092165c44e8b3a920715f4660863690bb0fac08b80491e7d205e26f831313fd1b3e18984ff09be14f455c8d5d07260abc3418abd18be321455b8c9717d224f481c88670f562fec684817b00de273410980e30d9e08e237acd0903051b2649183608ccf02d431b46099076211c3b0894d099e136c3c98b1d162e31f462f826119961b222eacecd0201025e0248665012e261a261c4e11aca2af46428c5f098516be64e8a5a8b0301d407581848af340940c081371215155e00a80170aae092a2b7cbe91aba092c12183890e3e12d451544c380fa179450b8b4519ba06146468bfa89771e1475844398092199405086090b8e158c72e43a58986090a1c3c2db1f650da65fa8bf88617248c10a850513da12ec51b8ba51af6090c0668c208093012405241b39d8636a2024c0490871054602b8f02816305145fa404986d200a44068049027213ec05888ed0af201fc6b18c8f070e2af2058c6ff06d201240588151169502c60148369009200ac406885d006e381c4eb8b57164e0e92024c6ff00920da418580b116b2232c63e8fe51f0a03ac06f81b281630c2c0248029101a0da43d088b71172205c058813b10d22fe45928f85157a32148128ab3030511e61b4815180a615e2058c02900920da4185815101620e9637c874308f1054627f81508617012426e8578837f341455e8f88811734240c040498dfe02c41b4803700920f9c014880d126a0bec04581bf027606044eb8b57116e2f7443481c11172205c1ae87b50b11070624d8f9a837f0bec1f38167074a16841b18ecb1af902c6014880d06d21bfc05884df062615c445c80eb01be2d644658c7d1f0a06ce65180711d4d02c6014836910ba06fc09d80b100a62aa42b883ab190a211c41d84f709e22af40e040b186d204ec014880d016215c445c8b59169a232c6608cdf030601e465b80b50366218c2d7863883670da4014880d11722d6463e8f890a7a13c42a0848319962e245a78c490a42070446886d512d6255a058c369027600a44068049108e20ec05884f709e2070455c8abd190a317c0c188b70e6201e44348d0b164a1eac6828a4f11aa120c16089df0de606ca0e0c369027600a44068f850a822b6c592848310d2160454788b716b22d344658fe51982060c31c8ab30baa176a058c029101a0da409d853d191e0eac55b8abd00e201e464b8c5f196e1cc4058826f0ece1db471f41bf90ba01241f38029101a0da437a88a30df2199c0df853d09da3b0c5a48039051e014c7f2857116b2211c41d88b7043a350c30f8eb50bc21f4c18541bf8efa199c451836900922af4642828f00a6061472f806b1c6a38f432f849b058e177c2f081c1001e15bc5a481bf00751bd6014880d06d213fc29e8abd190a317c45c9039108e1bd437c828f00a606141d5812d1565236e1f389351a4e0b2c1ae485d89c215e2417c2871a0a068c69041518a7a20bc55e884b107e317c0a886f597f61a8c37a482f89fe14f455e8c5f0dbe22e43518151905e3f440a88c8e905f01e45598d0901be0eaa408c4f10a79201e60683e70a560d740b6836501a2333417e8c670f66240c20f436f8a5633bc1f1836f17450a0e41382828f9f0bf40e247cd88a6)))) (q (q (ReplayFast.packedGroup 6 0x2de445c87bd061e246c24888f71576114c1f645b78d1e1d4c3ac86ef0d36232c0c1818100ee01bc4e6850f81ba09e2113c09b091600a4407868f0092089c45b8c4316b22d3437286ef14ca330431e86350fae04dc382869b139a01dc6d8801d0655089e347802910da21a4431809b101e122c37286ef044e04c409b83830f26143c5ac88b90ab61f0413c8587194601dc0748f930309156e014868f10d2218c5fc858917562bea287c09b0916299463e83ed0a8212a420e8b9b0e3e09e220ec3250656113c03b851119462ac21c1c68f005221b443488630916203c58e8b17162a299463e8c5f131e0fb42a088b906ce1f04187832b16c601dc0034367895216244a484db0f9a246a113c6ef0dca1a3c014886d10d2218c04d848b101e08ec3c9822715e22d645bc86370e0a0a1c5498c711bee2d8c05a818113fa124445c830f8f821ef448d88f708ae0c92113c68f1196060c0c0807700de089a11dc68f163a2c5c20c88cb15da060c0c0863700ee01bc7cc40cf8dfa1a3c01480cf10e202160f187f7100207940428b1d16b222d411d82f98d1e189c40d879317f6162438e8c50847700a4347887103ca02145ac88b515e2078c40087f7027a012431d87590ea63ff40cecacf164a164440e804500a2060c0ce83b883cb00a4347887103ca08ec3ac875306cd08ee014887116322bc466088cb169a2c446c28793016a1c143df4227874e09e2025c0490a5a13d455b8c6b00960eec40e89be810b00a4438809b009231f4296813d119627746c280850305078e347813d005221c404d80491cae2c9c5ac8b4d1196277463e8cc11b0a14b4009808503ca18f438580b51216010c1dc888310520e0c77c85da810b004c022890b010a02cc4f383b914a226ea067c049014219ec7e4815d02c618ba01ac57d019e089c01a81e30dfa1a3c3b08029101e026c245823b10e213ec3db423b8092027433e85c90d1e0fac0a9819b0256034417c863683c7280c01ac0350052089c40780cf0b9215f434780490b4a04ec37e863701362bc4660848b119631f45a681810a8222e43048036806b00a4347857d019e1724113880f01aa1bf401a40d590e204f43a44035844e026c2458029101e033c34780490a3200d40f180d50ab60184068800f0946264a0f1c1e30a1e3b741ee41e38092019c3f9830f0b5610740f1869d0dae09e411d80d109462d8211dccef04ee0d94117403580521a3c113880f0136122c28c80cf0c0e00d406a855b00c208ec2d587b1179508ee2e4857d0d1e00a436d86d7185620cc4cc89b50476258a2adc3e50a6b0d9476e40d58792019c3f9830f0b5610740f186d704f209dc06a822e806b033c014868f044e203c04d848b0a3200d41f183dd106e2f2a28cc4ed14aa14ba287c0d702ba071201ac0490b72019c3f9830f0b56117c28c869d04f200d43ff8f18844f1bf4113444995860d0a113c0cf0b9215f434780490142089c33e83fb0da60a04095806101a21d840a9863702ea0be65b28a7f19822c443c94227844e15f406785c903ca0f9c02480a10d1e0ea47e58d4f05960b2420f8fc91eb20be4030855a847700a43af886d0c6a2bc46608c7d16223a547f84227819e17242be868f0092169409d863715e233044658b111552060c0c086e5002600dc78b89e913ea0214002896a83cb00a404d868f009221c409e863915e2330446589dd18fa2d346c281830a5a2c9c45a80130fee20040b78589103a0ee4021808505ea29444f3416f8a5a00a441d84490f56332c6fd80ff89061502067c6fd03ca033c04d848b01fe012404e809b0d1e00a414084a510b903fe0f280490c3a158c2b38ee3019e026c2458029101e1a3c056816f10e2395c59387b700ee01bc5ac84f509de2fd432b88cb18fa2a3c7b189ef1b0a136407f416f80521a3c067880f03ca187c38c8cdb009218742db857d044e05ba0f2c0490b6a1884067871904761bf438c8029009219f4407857d0d1e0794438813d1cae2c9c621807700de2d645a68b570eb2232c6608c551b0a18e41d38f9883cb026c014868f101e012433e871919b615f4113852f03ca04ac030827908321e4c3a8850f0a6a33f436d855b8fde16aa287c52f186e1b6c609895b133110662458029101e2c7458b88cb14ca31f462f818303020fb42a088b7117201bc6468bf917ce1f042278324844f1a3c02485a50276143c1138b1d162e232c57686670301079604d80290d1e203c38c8cdb083236dc1b1827903ca13846b38abd157e317c62a8731175631420f2cc370f0e079220cc0670fe616ac1878787083a079211dc6fd015a00a406780490cfa203c347823b10e2395c621807700de1d643a989c4847702b4014868f019e203c024867d19b616e4113816f82ba05ba113c68f0092169409d90bd0a1e334c58e8077119606045548cb682df0d94006800b1b6e089c3f985ab061e1a7436e841908be2a12067c16f047615f4024861d0c3e158c2b385b71dc61c6434780290fb221c406786d3025605343b0855b0f25033e37e87190d1e033c3b087590ea61e0a0b7c6fd02dd1f66006893482df01242da867d047615f434786210e32033c3b087590ea61e0c3ec806102de24d23ecc02901361a3c5858adb027a2c8c1b3c13d0052026c46d8005016a03040c089f9190a275c6358abd16ae0ee429688b70fb2) (q (ReplayFast.packedGroup 6 0x15044858ab7157a010c6358c5f07720e0445a4339800e037c07586ef0dca04f401488710136012472b8b2712162d645a6804518fa33047b1863d060f1d4c57d423b81aa019c02480a10cca24fc3c4823b03ca0c1c7388896861f37d42f18fb0860f001c07780490cca00a459d8ae90b2a060419c8c3684771e2449f80490cca08ec3548897192a1d2a11dc0490cca2cec32f85951be21d2c59741e580921aa206ac02900ce21bc003809b09fa205c02480a10476199449f81e504f223b409587850872035461b864285f3178c080423b80ce026c27e8007027a23b413c41e58052019c4378007013613f440b80490cca24fc13c88ed025612ea0f1c0150af1019e0338280810b1e647494067810a019c003809b0092246413c84dd01de3eec2a08ab9157a357464290250af2005400b8389072620742b7408580ce001c014809b010a22dc5ac88cb204a31f45a78be903c609e426e80ef0a8214f40c0818508ee120c71c81370a5212cc12141e38dca00a4003809b010a22dc5ab8c5516b231f44658b4f1aba019c024875f04f21374077909d0b0e06142798a69181615e2042c0670052001c37286ef010a1d4c31982871bee1e845ac88cb1f01021637786e500ce00a44348863000e026c024827909ba03bc04287a110962d3c5ac824d1aba232c2bc816f802e0e4a033c0490142199449f816900ce10e4738889a829b0124790889a821b01243328aa1005212048228f74810b2c940148587050e2c4c58e871f17d2232c12582490302061400a80b7007e052a033c0490cca2a840b481cd0cbe27fc7ba40078d1e001c08b811f010a019c3b086fd02762aa404d84190dca1bbc642848b0f262af438f82611afe1502033c0290d1e001c06d8117010a203c04886fd00cd02466c289d9164d019e042809b091600a40038117101e2d2401e811f01b61a3c03388b71b621edc5ac8b5100ee232c5328c7d131e06042a08131099a13646518bf51a0a29343cc8453086e1072033c0850136122c0148007022e203c06d868f10c621a443680670eb218cc0c089fd190a275c4c78abd16ae0fb42a0824111720d9c3de891a80cf1a3c014886d10be026c0038085101e122c28c8b4902c6012404680910f6a033c1cb8db700ce035602485c30c260432067c3e319de0c1c6e640918dca00a43478df710d2218c0428007169200f408b811f009226fc2c3823b02620e0a042c8d7000e2d2401e8117023e1a3c04287610dfa04ec55486e50dde27e46428c97157a2c5c7c487930e3e3b4c57d8d6b17ce09c42a084f11d1d02160148007022e2d2401e80db0d1e012401a8871027a361437e89f9190a275c0f281e318d6330455e8b1716ae1fdc400852d116a05bc17c85890c7620743ac8e51077100d65a48049011e0bec1f381631a9a0f9c1278fa307b5001e46b803510be00a40038085101e22dc5ac8c7d01223c445014091806a0124003867d07d634f41d1808907a6066a042c6fd012200a401a8007010a012433e83fb013e1a3c0a989e105be0d1c23884a48123001c0484085809219f404f86d307b2240416484be800f00d442f868f0052021440788b716b2232c06780071cae361403b806f01a9033e34787610dca033a042c0350d1e00a40a6885f0dfa02120a6c3e7006a012469383a31b96378c49a82c705960f3c1e9836314b639243d9841f0fd6118403440518092386a01ac051006a012433e8b2a8123012433e868f013e0fec369814d0122159c1648f190c3901463478029009201442d2813b0a1e203c37e809b09161b9437780cf163a2d645bc8eeb142e22dc45c8b270ab61f045a28037030227f46428491157a0c3c192832b04c22da4021839a8a1f1bf43478051027601242d2802901361b9428780cf10e2078c5788b1d16b218f46de88b50fee200417c450f8092028404d80510b4a00d434780290dca033c5d2850f121a170c2b2867b08ae21b427f897a8a1f014402485a501361b940678b59163a1bbc014868f116e2f7445c855b0cf61ed422bc8071c69033e014868f0276232c63e8aa90306060401b822715a63fc43948b1718be033c2f283a78fee20043d540cf8d1e00a40248c43019e21a40228590844f3e246fd80ff1bf6204466540cf8d1e00a45768c5f0c6e1cc405a89f312d501463478029019e203c0288871027a2c9c74f8b5900ee01bc4658d8501ab00a43478b2716ae31545a68cc116b2277409e887100921b9437783a7196e02d405987d701aa0ee43a987e513b5014606780078dfa16dc113809b091600a4407868f0dca1bbc0038b1d16b22de477588b7142e22e42ad87c10f7a246c1208abb09220c3c1928b6908ae01441cd424189160fb42a084530952144447b8afd155d001e37786e50b6e089c014868f0136203c24580491196299463e8541000e22dc6218b4d16a22d5c660898f18aa1f5c12081370a1e1644567858704f1143e3d287e50fc20c94194891b085201dc4a58b5a848300a44078e9f030201dc0378241196d001e014804910d218c40c1818100ee01bc2c88acd0a1e001a2dbc0290136122c40785b90f6e22dc5ac8c7d0a8212a45328b4f17d21a3c3a987590ebe1bbc3c885b70d3604c409b827b04f2273420e822501d2008412245b98d1e18cc01488690ea61d643af809b0916203c3778287152637dc5b185b716b2) (ReplayFast.packedGroup 6 0x1e8c4db8027021a26720dec007136e017401d8d85016607ac66e8cb6801b00ec02e80070e8a012433c89b7001a034c09d80eb0377043422d41b98092001c33c85651a850436014848d09be150455e8c8518be160466e90250f420da477f40eb807601740148049000e19e43b884ff10da1d5c55e8d6281a7001c02480d28027017409d8029007601243b884ff10da004c6b182d50fee200455b8abd1982312c6428b3102f225e466e8825137d003600389b70e8a02d402e813b07ce00a401d848d009219e43d18037133a00340358a5b03060d9464289d7157a2d5c7c48d630a82179427684f109b633ac68287f710022c92006c049000e19e46a1877b0ac6003201bc02909fe26546b180371a2902d6003804916710176003827e8077001c1474013805222dc74f8b59169a232c66081810c7618f400980b5008a32da018c285000f1bf401d805d0ec200a40038031101e026c24580eb02a613742a08abd157e317c62a8f53116e1b946fb858681d700ec02e87610052001c018880f009204ec0758af1163a2d6437287931ea622dc3f68a170dde37dc3d582871b2a1c2438289f90c6e325c4df804f04d5017637e822d007600a40038031101e026c24580eb16b21b9445b88b910be043402e805309ba150455c8abd17d2321437787b9020b34ec143405d800e0c4c0248665020a01744c3410d8052001c018880f01d62d6445b8f5300763c441c28abd190a381c0f5830920b10416024856702362562075c031091600ec00388cb18fa09841f68541158213c426b838b151e341403b806f17ea037c69d405d809216542cc81011d6100ee37e8029000e00c4407809b091600ec13c84dd0a822af46428c5f1ea622dc76c8871045a03bc373403b8062026c2458029000e203c01d827909ba150455e8c8518be3d4c50b87ed0f563654140403b8062026c2458029000e203c024822d0cca09e426e8fbb0a8201ac55e8c5f116e39a40864031806200ec02e88d7045a00a44388149000e1d8427d80eb1e06054426e8ab9156e2af42bb8be91982317c1a783810c761ee43df40eb845a00a44388149000e1d84024867d022a1d5c55e8a41162e1b943778d5b1f1241243c984d705ad0356725863680bb1bf401d83f10092054c0188007013608b420c809f00ba03541f88049013e19f40828ec503120bec07581b911320bca0dcc3e3038a379c29588351b4d03ae02485bf186d0356024867d1e7d017637786e5000e1374014842309fe1484825884b107e1fdc38f8bf6807700c40038029007604e402e876110e21bf404d84fb083223b420e86e50f261bbc39d87090e0a4124674863a80bb1bf4018803b0272026c00384fb11da24fc024866500ba0be43a681e480bb1bbc37280070052137c6ad8abd157e317c62a833b089500ee37e80070062026c1e9813b0076014c26e8aa911da27ec64284f709e21b943778be9157a1ee42a08afb1ec100ee018800701360f4c20c83d902761d84024841d0dca1e4c377873b0e121c141e2838300ba00ec42f88991b7a17ac57880ad119629140c0818304d603ac020890a80bb1d3402480a1006203445e5816d037224bc02e80d50d3a1ebc4b2823711d6126c10740d58f621e2c34f80d51b761254482403b87060124050803100761e2c36b8e830c0a170a01dc74d009202840de803b0ace15943028f5903d21dea01dc1bd0092028401d87af04ea17ac2e1852b06de1b6c11d832d133233f449b87d0807706f402480a1087206f402480a10076170a0dcc52b0a4a06ec6f9403b809202847ac86db037200ec06a82cd0a5506f63a680490d3e158c0de86bf11be238c295823b18ce0bf448280d50f6508ee11d8c2a878b04ec3b08029000e012406d8101030200f44fc89d719822d5c6de86370f42218c43489be87071d3402480a1090230342308437000e18840248567090230341c1892f10720f141e68e72890301242b2862088c31d342308437886e1a7a230c6210c3e01242b380a10b6a0e0c497883906e2003c0f4c2fb03d201a221cc7b30b36170a21bc74d0092158c310441d806204ec3b0809b0052001c0248b1d162e232c5228aed18be40940c081830f4203ac485804500821bc431e863704d613c45fc8e1f197e088a20cc007005210743728f1717561bbc1138287157a317c20c441d800e137c0148b1d162e31f462f8f8508331e846fb8efe87b304ec3b08029000e108c27f886d0b4e0f6437286ef06263acc39d87090e0e344c802897887a7026c01882a507a50f66014800709fe169c37286ef213a3acc55e871f18be2bec36f87a10e822fea1e9c93f00920f4c45184190baa0f6220cc6e3167616543a543d9809219944b743d3927e00c400380290b4e3acc38c81e513a204021cbc0490cca197c321828a87070124310861f0aca16d43d982fd111508be11786d886cf012433281cd0cbd0ce602789be847720dc1f2400d801a2d82018c6fd0061035644c88331331019e17d82fd0b5500c61408067000e026c13c84dd067208ec02480a10cca00c430b8574806324fc003823b01aa09e4763802900ce026c2058049014200c4790889680631e2444e80490cca36746f880311f6108ee0338007013608ec13c84dd067300a404d83391b0a024464289191d090ce609e802910e2001c04d804901d6037c19c89191a22))) (q (ReplayFast.packedGroup 6 0x34009809b11aa06844a8824304962e2c12e825f0e6e3d22054c00d045a004c04d80ef062613a402d817b13f627f46248f2d01521854651909a822b00341168013013603bc18984e9169e2d645a68be91892232c6258f2d02f603640cf810d8486040612e825f1aa903661168133001a004c04d86eb0f2901561168013000e012433c82890f4601544d240d3842a084c23740b584d625c4134405b9af62ffc6d0403793da02d2009c22d001a00dc06c80131d8e034c16c800700b6034c02490350ac61ddc44886790946178430c40d3800e016c02490350ac619e42e3401381b200341168013053e034a06fc4cd09b22a2206cc049000e016c04bd0350ac61ddc44886791a85016e01b800d045a004c0298049000e016c44887430b2a13846b3829f21562af403584a3190a05ec095865a80b7016c0148037101e004c116800d0092001c33c87a3053e26742708d67157a317c04b80d3062622c442f80d90bc2128c25e40d38092127204bc013001a08b402d8007009219e43d1899d09c2014c01480371ace2ae45f48d7b157a317c6428c491aba0a7c40780d3081e0c4c1c7839311620d2c157885f012e04e4435817b00de331a04bc049000e19e404b85990b7a34fa069c049000e19e401d808d17a9016e0148037101e0034116801300a601240038679004e016c4488743007216543678b490c1e1924855405b802608b4013800d0092001c33c829f01a6037c2f0860d0946016c2e040df80920364768889a81b3012400386790cbe230c25e40d3809207940dc85df11361ecc2cb8096806f012400386790b3e00dc3bb90351122384202ec12d1e6100de01b859f0092001c33c805d1122185c2ca90150bd9017601b822d001a27b476384dd0026014c0148049000e19e43d1829f0142017444e899d0626034c781840b157235741c982ab1f61034e02480a1000e283a02ec013045a01560038049004e053425e4037802608b40068049000e19e405a88910b2a0a7c7ca40138092001c33c8013006e224430785950f0a230c8554037806e08b4003828500fa01244d9848b0026036c006805509ba3b1c2a082d9157a42ac642817b02560e5c02dc6470979015600389b3009219e401d8b4900b619243068888806f004c02480070cf2167c01b88910c2e165480a8784806f012400386791366167c00983971be2230c4c94013800e00a4116800d0092004c407848b006e22443a1859509c242ac6b3806b15722aec6ae849106560aac06c840d0ca6355c69380ef0626126201bc0290026203c00389b3045a00340248679050a1e8c03e8037133a13846b28abd190a317c02a80ef081e0c4c0bd88b10256217c1d640558052004c407822d0916001c142807d001a012433c89b30f4600dc4ce84e11aca2aec248832b055600ec0de84c7081a349a01bc013045a001c142807d009219e44d987a3005200344ca81b9006e03bc26e8d65157a32140bd812b06ce177c3d98597215619843f48eb119ee2f5201bc1b9000e26cc0248679007606f4758821d17aa36bc3d981ef1cc5004e00380490cf2167c05a88910f0a057c6f88a5b132500360038295000e09fc006848b0052004c08a8037023e036c407813b144606044318869190a275c55e8b571f120fb42a08f5309e2135c6794037802601240808599000e19e401b8e0d206900de0038049002604042cc90ab02361d1433c86490c1a10f2009c007052a017401b800d091600a44078a6f0026001c3a280490cf2034a01bc013000e1d14024867916ce40d2009c007052a004c01b805500b902ce014880f09fe21b432883ec80ab0034014880f000e1d1402486790f4626dc147813b00fa043474f886d133900de0098007136e017409d800d0052203c0038745009219e43d1828f006e01f44ce8e9f030601546428abd044d004e0038295001a08b40038745009219e4147807d04fe1e8c014880f0916004c0158f110272267455d8abd0922321462f832b02f6260c00e80b301be4022059c0070e8a012433c822d002609fc09c8029001a0a3c03e8f11157a32140bd880f09162aec248832b003a3aac55b8c6b09f600ec65b901101660eec42f81bd1cf219820dec049000e19e42cc8bd4802700342458029045a203c0038745009219e4009840f037a228c3d1828f133a01f45608abb09220ca416f8b7d02ce16f45eb8d42837b00a4006822d0026103c02e848b101e001c3a280490cf213fc0f283ed0bbe2aec248828f00fa06e4194889b0f660b7c2eb859702ce2f54784403b800e01241ca4013800e1d14024867903ca178440c90ab0372350c44d8ea50cc10036003829500ba00ec00387450092003400980db022a047c080808f037a04ec0868181190a2af46b184ff133a30120dec049000e19e481a8599166503ae003822d004e1df2009c00d0ea200ec02e80070e8a012433c89b7016a04ec009810d01d626743bc8b370d3e171c30d806b0b92060c706890313f1004e0038745001a02d44db80490cf2004c069c77916e9003602e803b000e1d140248679001a036c08a811f0202023c0de859901a62cec0138a94837b01240038679027604340c08c85157a358c27f845a81a7012404780070cf216640b389af0515003601d805d001a00a427d8d63157a32140698149156e31ac43883bb037a001c3a280490cf2) (q (ReplayFast.packedGroup 6 0x3bac086411d81b61234014800d002600b4436810d101e01f43db8e9f09f204dc6468be6821b001c3a180490cf2187c00983e70a6a0e8a080c8b501fb1af45ec402d800e00b407e8101021a0a7408dc00d00261dc42748313005221b427f848d145a24f44788801089a1cdc66a410d81fa042e00381868203025c07ec00d005a13a41898013005221b40778eff035a2d3c5ac8b4d0062357462488cb1896019466e8db3071e368479690250b020604701851d07de0d2c651812b14d60a1c76f876b11e220543648972805b004c014886d001a0124003802d030e025c3b880eb09fe1384246853b15722adc5f48c97189603344bd897911e6247c00e8b8d108e02cc70d401d919a24840068013012e1dc479986f7050e345c4f881a113be007407e40eb800e0a7204bc00717c100b60168096819f23bc2d1402d805a026c0098771001a014c09d8029035a2aa4423883b13f627e44eb8be9192e33045ab81790e822fec5928add070e14142858d0509ce06846bd83a4812f00c408a8065801a004c014886d09c212342a08abd190a317c66e85e50e820ad402ccbfb191a380a02ac0491dee00de2d4849707ce0d1c1a08099058e148a016c00d00a6004c09d84ff1351004e0038013005a00dc14480eb00b100de014803700260034116809b005a38ac03e848f101e001c37b80550512014c09c8ea913f627f44eb8be909222d5c375832b0ca622c44c187c117f619ac57d8239042e091202ac029006e004c006822d013600b4715807d101e03bc18984e90e9e22c417082e51d8100ee0138288805b00ec003802d0e86004c4d58037013608b4006804900aa226c0dc8ec705b2301202ac03b000e004c01b809b045a00340248055005a001c3a18049002626ac75b4059800e1d0c00989ab009219e43d1403b800e00b43a18013135600dc024867907d20d5c08e8963144a0d8c49d8c5c805b004c04d8037045a0034024800700761df4451802d0216015676382d9097900b6003804900262694144877d045a19e401687a28077004c04d822d006e01f4247800d0052203c37b803b01de0c4c2748e6d14e20ac408d86eb00b60a1c7ec82bf1c5e2764458403b800e012406787771122192c01b8049000e033c01d87510236004c1f48029013608b403e880f001a19e4080810d00aa025c5a488c3007a166402c865d038a0f8c2e4834b09da272c0a6811f10ce23bc03288b0829b218481c891f177d047e0068013013608b40148037101e123c03e86eb18421bdc57d8a5900a62fec5cd88d10656401c5318a3313fa07ec1218b8f1d510156009809b045a00340148037101e123c03e811b0dd61bdc0868afb0092001c01d83e90cf2139c26a8dc120ae23cc0ea80971692230c01e859900b219740e285c90696272c6108055143e286462f8a6113c640e419582e91735025e0248007012e033a086c049000e033c01d8751001a08b408d805300260fa404d8679042e1c94490810d1692230c2cc80590cba0f8c2e484ed15322db452281fd04d904360248007012d040601b8049000e033c01d90350ac61ddc44887510026026c116800d005201f408d86eb00a60fa437b8679108e20ec30c8d430b9219345a4803d00b207141a5810d10ce0afc5fd8cb5030a0a1c11c89f9042e2a5a067c013013608b40068029006e203c03e811b0dd6014c1f486f70092001c33c80cf10be226c3da85650076047c5a488c3007a192402c85c90c1e1e8c2a383db0696272c086874f11622d3c5ac8b4d02e22fa438b88cb0532312c11c8c211d5204041148dc104850436014822d006e004c04d807d001a272c37580530dee012441d814d0616057c6a98afb15260a1c6108a5917f62b34651858d037a07345198b9f02190736009809b006e123c014880f131e2a9c1748b1a837b00a4009809b045a00dc03e848f101e00347548e3113fa251c803415f842e1da46bd872512423a5a0a6c0291076004c04d8037091e003440786f709ce25244a1814d1aa6389c546891a829b250c4a6800d045a014c0148037101e004c04d82170ed22a5c5b68b6f033e328c661411f845a004c02480070cf200b46a140cf819e042e01d8049000e19e45a488c31a19033e01d8049000e042c08d801307d208b433c802d1d6e350c5ea85470aca3a94067411b80260456003828881b31fdc4e440a986263574624838f12a2235416e40378092001c33c859f006e22443bb85950bda2cec05481cd1772225a054c049000e19e430b9014806f167c02480070cf200dc708903480ab0814664847c806f08b4006803701de00a42cf80130092001c33c87a30512151c2a589a51356009c18984e903ca016c02a806b14b6230c05680c90cbe196c1ed885f113615f416f87b5022a22c43fb80a90236047c5178a35146e312c53a8b95071e0e4c79682b701b2354c2c989231c4d047e009809b001a067c274822d01de03d4121873704ba097c12b8d55174a0a6448c82048237004c04d800d033e00a43fb822d01de0c4c274805b004e05ec71889fb13f21cdc5f48d5d1892312c121838f0726085415b859301b3247c4a889071c4d02a6014822d0626045445887f7001a13a407780a91a1229345fd891f01b228d451b8a75172a0e4c4a888d5058503661168d09149a0034077831309d2046c161839314ea2e4c79680d88237) (ReplayFast.packedGroup 6 0x31ac55c8c49002621c40a484e109f615dc0248031013e001c33c8039062624f4193834f034e3cb43fb8b250b8a15f437d82870eda18fa02fc00d005a004c10b876720910166018810a80730124018809f000e19e436981171e8900d60038031030e0fec01680290026012c0a4887109f6003443a8ab718d60ef416f8abd18be2aec4c78c97157213842bb8049013e09bc18d82711e66085c0eb8455009a232461080350fee0d0c17a82ab14a6277c5444035805a00a400988711162260c4b0884706be1f8c2c5401d805a00a40098871001a13f400e803500961dc40a48f11156e325c6358c4b05b63ccc18d81471c8e033467a8d01104e0a6c146892a806b00a4016801d101e004c43884fd091600342708539157a317c4588847156e312c0188007030e017c37b8d54803b00b427e8029002621c4006801d006a00e426e8539156e2af464b8c6b1896317c0d3804b0ee2052416d850119ea34041938a3b1255012e003803117c100e6003801d0e8600d40248031013e00b427e8029002621c40068679022e1b4c04b861f0256061c3b885c901a214fc16a817515722adc01e8c9718d633046258a1106363ccc16d8e47077a18fc8068cf51a02075460b8c21104e3d7c4df8a0109b2236401c401d805a00a427e800d09c200c401a8539156e312c6358c9715722fa40098871000e2f840c3805f0292046c5168a1105b603342818f3319ea34041de88f303a62324610891f1ebe007460b8b8d00730af44ef40358062001c2468186806300c401a80388063001c01880590f02012433c887a80730034009802d027a00a443884e10a82344455b8abd1982321462f8d85164e0ad42f280e901ba1fdc7ae8bfb163218e456e864e806b001c01880591b3100c601680290062203c24581988063004c0168027000e00c406d8d9912b900c60068029002600b409e84fd0062001c3a1802710e2012433c861f050a17242468d6312ba066455b8abd01d203743fb880118d633046428c5f077a18e431d8cdd116a3d7c365804a806300b40138065006100b60038035053a012401680070072267401a80b103221d0c60240b1800e00e43a18049005a26746ed4055800e26743a180490cf22cdc2e34051822e319201cc029001a13840288d67157a317c01c8313132d00e6006805500a213846b38abb0922122c01a802d0092001c33c8117007219fc5e68901181a00d41f581170052203c02480070cf2066c035808906520d947a34051806a00b402480070cf2027c0288fdf181901460288313006a0fc400684e1000e02c406d8ec502aa0bec0c381c5091a0d2c0fc40b1806a0fc4024809f00aa001c33c819b007219fc4804051806a014202ac097006b00b40098049000e19e401a8059134a01543a18963125e2cdc81b408d8a3e39846f44055805a00d402c851f013600340298013027600a402a831309d22aa44fd89f913ae2fa46ae8c49192e2d5c6bd838f1e5a3bfc2f289970f420d2c42f886907de37dc7828cef0f560a1c0b68a6d03ae1db4056826b042a0d8202ac029000e00b401a8059134a026c0068053009219e41f4808d1b66015477b889f181a159413981091aee1adc3d1408d805a00d402c83e90052147c04d800d00a6004c09d885f10c621a402a880f00fa3aa418286f7049a27e416f8847192e37a46668df70f561bac0b689cf050e00f417b82170ece114202cc00d00a6004c0248007155227ec64289d717d2312455e8b5700b21d0c4ce808d09ba0a7c2a0848b01423012046c007002600340298aa913f62fa46248c85157a275c5ab8059133a1d0c4fc8cc10276012433c829f0f461d4459b8d430c322d242e4808d01a901660148013001a13846bd8227186a17947c28b8909e224b436a8df707421eaa01ac0070512001c0168781002600340248679006200d426e8467037500d6003802d0f02012433c887b00621234014800d002613842a08abd190a317c66e85e5006a0ad445b87f700b100d60148013001a00c4261803510be21a4058802900260034018848d09c2150455e8c5f0bca321466e812b117a060400880dd1bca32343d588010e6102c6016867b1c6900b6003811d053a0534006810d0242004c3b8802910da13fc246909d156e2aec55e8c971896124462f8f331a02069c01680b3107e2fec058807300f62fd2058c029101e00340098f33090a301c0588eba805b00a4009886d021a13fc3b8800d029a427455b8c4b12f2247408e8007005a1d0c0248679013e0fc40af819b1d8a044417d84bf1bde25920afc00d002604343b8812109fe053484e8ab7192e3ccc08e812b12020b6c13880110d25053608e8007005a1d0c0248679022e0fac30f8d431e2a2d92090c10b023b004c0868771000e00b43a1802910da003402486790276014c08e809b1b66053451181ad15521fdc400883f13f627e45fd8b2517d2325c6608add02f217241c386190c3e141428585671a0a04840d080ad0d221bea0a6c00713561d0c0248561023f2d240478c04823b004c3b8802910da003427f8aa913f232144eb8c4b157a2d5c4bd853f121e22da086c00717c200a473f8013001a00c4246810d09ba3eec2a0807500da2af46428c5f204a2734219410d805a00a4018801310da04746d980350219047601680291cfe00c4246801301b604742a08abd18be))))) (q (q (q (ReplayFast.packedGroup 6 0x49447283f9062221c404882970fee20045fd8423073e0d2c06483b914b620aa211c09b0a361a84664431187f226ac336877d0622296c06480cb1d96225c32f431187f2108c2a684971262310469783112082225a211c3f90a2a150c69940079c52001a20ec8bf000d1066691800686470c8c00343df87be001a186c30d000d063e0c78006881f351c003440d9642001a205c843000d0f66505800687a7378400343cd9d5e001a1e2ce53000d0eb64cf8006874b39bc00341938326001a1cece99000d07660ec8006872f11b4003439598ea001a1c5cdd7000d0e1e849800687072c1c00343819caa001a1bcc72b000d0a5e14b800686eb339400340f981f2001a1b7cc53000d0db61bc800686d3290c003436798f2001a1abcc57000d0cf66238006865b26e4003432794e6001a18fcbd1000d0c762a88006824b0494003431994ee001a18ac859000d0c2e5d7800686130c640034207840e001a180c877000d06c60d8800685f30c740034197832e001a179c315000d0bb618f800685d32bd400342dda116001a16ad081000d05fe0bf8006859b3dcc00342bd8c46001a15bd05b000d0ad63fa8006853f1394003429b9c26001a146ce3b000d0a2e70b800684eb363400342739cb2001a136c5e9000d048e0918006824f049c003426b9b56001a130ccf9000d096e312800684af34d4003418d831a001a078c0f1000d03ce0798006847717d400342398bee001a11bc5f1000d08b639a8006843b1ccc00342198e4e001a107c5ef000d07f62f9800683f7172c00341f98e46001a0f7c721000d07b638d800681cf039c00340e581ca001a0f4c5d1000d07962e7800681c3038400341cd8aa6001a0dec5d3000d06ee2e6800681ef03dc00341b98ab2001a076c0ed000d069e2aa800681f703ec00341918e5a001a0c5c72f000d05e642b800682ef212400341759082001a0b8c845000d057e41e800682ab2144003414d8c02001a090c5f9000d047e2fd8006823b17f4003411b8c06001a08bc739000d04565e38006822317fc003410d978a001a085c57b000d0426429800681ff213400340ef800e04941fe88c501d7001c09283fd19323b2c1b283cf02ee2d4a074c9a1161102ce003807900e2138439c8d8d0a762ae455b8be915c2330462580e9170234644208b8d0eca1bcc05940e9800e1ce443c88730f5627342e785b10bf50376488897681ab001c39c88e71082416c5fd8ccb12460864334895281a30ff47e48cef09360d9475040b3800e2bbc35a86388163068444082c31492289a04bc00710de37744ba8755170e2ebc41e892a80cb001c6428c5f00ca149c52188491db21a8c45b4069800e27e466089fb15c21eac2e688770bfa17fc31c86cb0e0501960038c8518be149c45c8a430d45017e0038c7d1196149c7b14059800e203429f87b7157a321462f852706e9015600380f1101a1cf46cb83ab16b201e445c88b710922daa029c00701e20242028cf7f00972f3c1d18d270f6620d44af4049800e17c42f988e68087001c078827e8073001c26e885101e63f9c5a78b591aba232c63e81810a7a15041c780b90962111c2418a9e806b135c07f40318dfa09fa016c3e7058e0b24016824f117a0e72016cc67049e0f9c16582c9117a3f241ed8c0d11360d9451288a5001e1fac0f68301067a01a2006c3e71a9e0032014cdc311890076003873904fd004e33d800d07ce32641658d51185d003612783e71eda1a9a003c01d000e0a74014802d003a001c144802b006a004c014802d001a001c024801d006226ac1448aa913f233040a4874310e219e42e490130c7500d600e8007006226ac3a180490cf22cdc30c4031803a001c14e802d005200c4407801d0136004c438813d00fa3a7a018c029003a026c009802d10e20034024803907f200d438c804b0062052402a8053155201444fd89f913fa275c3fb880117d231ac50e8b5718b617943d58b25139e29b402c806b14b602b40218e470772141c68282f5090e2d0a02cc01d0092001c33c8039006a012c44883f90b8a264c2cd859d06da003a02ac01d01d501460168013001a00a402980908097001c02488910cf22d2430b808f0315010e1a5835f1d2212d41244039803a001c14e8029005a004c438800d027a03bc35d4035803a001c14e802d006200740248007005200ac4d2811f000e00744d280491bb500c608a801d802600a40168871000e00c401a880f09162f840c3814909f63c4455b8abb157a31ac2488c5f10aa391c00e8be3034e0d3c777807b19e1007602480070cf2007401c899d00621d0c0284039807200a401a880f006200b40098871062622c404b8f2716b100e600684e1005200d4407802d002621c4025814909f63c442bb8ab7157a325c6358c5f00be0ef4458898305ca211c3d58b2514da016401c876d1d5900e6009802d0292003418d8f3306bd00d600e8035009200c404f8054806b00b4014801310e2003400384e10096052427d887515722adc55e8c49192e31ac62f805f007222443608035062624f419381a71e5a1fdc5fb4035800e00e444886c1009600a4006802d10ea2adc64b805f0026052443884fb18d60ef455d8a1d15722fa427085770062061c3cf848d006a096c0e9804305da09a41028215087d00e60258029001a00b443a8ab7192e017c55e8c5f1982) (q (ReplayFast.packedGroup 6 0x1bc402e853d12162f9c00a801915ba091408d811f042e057c2ee406185420096078809100c20094029833510be049444b82850f6a12341998341157a321462f818503020da445b807500da04bc06c43418a5a0ce429f84ef1a090cce20689d716ae0da41fa4125866a217c199405381e2014c09e8d85024a1fdc4008c8502be2c9455e852d0672341426684ef07550ce624184d90a810cd633689b3066a2674168828509da358c55e8c85030204ac1888660866b21bc199c4fd06662af46428c5f030a06041b48741116a04bc09a817717f62fd403a82848667358c14242d1933a0b3a012c061012203c401283e70422076c115802d0b5e0d0a115c3e718ce0bec17e83cf03561ecc1cf882d167e0b2420f800f04560daa108c3e709da0dc412741db87ce3db4080802d086d04061f3833702020b1c2648a5a82030bf41f3833706822cfc1638d4f08760e7c1b28cec804b009404880f109ba0554080885f116a2d3c5ac8d5d119631f41c98185030240942a08017026e1234485410181e2024426e822f00c2009407e852f133a1e040aa8cfd199e24c449781010422076a117c06b1fc20282080c92f12622674117841f05a21eb447089050db604042e242d1925e26743d98cb912ce23e4471869e845f267423188fd11f60d145ef84930f65084626e80f10792319c17e841f120a1ecc21082850db208bc3da848d042202b47dd854100da01d455c8bf5149a29e20edc37318ce0bf420f89050f66238436d8285091a3eec24f81018f3a259a07ec155070221b407e402580c219b44d9802507ce040444d82cb03560d0c52d83651d9506ae1f3837682030f9c0b48fc90cbe19841638597035635d406587b314b60ce46a64025812200944518332804b055404884dd01e2009442f8100804b055404884dd00c226cc0b4866d01e2197c2e481db09da093c476909d1b2e10842128ab915ce2d646ae811d0f4210cc1c980251e71076e33689b302d219842cc85970cbe076c1d3833507ca035c41b8a5b001e0b443d943358b9219b419a82850b8e12342a7854106aa04721d3ccef01ae20dc52d800f207e1eca030c09101e201840f8ce07169632144eb84d9099a2af45ab8f89035b0da466583a702df22dc45c81770709018604880f102de2aa464289d7157a2d5c7c481f1035a26741d1806110be303445b88b50f6a1fdc0af87ab164a30747c243a387ce13b429589691ac60e76163832f038101861f3839d07ba0f8c6668a2506c605b452d831d1c9201846a68bcf083e363c3d9439d87ce319c17e833713220b1c4978d4f073e1ecc1b2833991c233b20d6caa913ae2d5c4fc8c4b1982325c27f81ad10da2aac598874102ee057c066833883e313740aa87a10faa3e120b7c09101e205bc1f381f11136228c16584ff12d20d0c1bbc3cf1d9507c61f3866d01e207c44ce82cf09da14ac1b8c969067f0b1c1a1832f87ce0f2c1cf41f181e213fc4b484ff03e20f9c078832f0c82319c17e83d5079614cc76584c1073e1ecc41c82c90b5a19142e2432f89fe0f9c238845d0a7e14cc55e8363190a397c0e2832f073d07c61f380f11d8607c41a08ccd1d3a0cfa1a0c3e705fa0cdc5da8dc6866f319c1f3841f018a3f2a0f8c3e708e214fc55e8c851cbe32bc1f18cef058e10ec1b28a2519da353a062c3e7083e32bc1b180c5073e0b24091416f81e213740f8816f066726743be866d059e13b4476812b062238f2167c77d0cda0e8a0b7c15509ba03c427f8fd10d0223b484e8b59026604b455c84331aba05bc4e641f182aa217c45186bd1fa1076e238854115722af46ae8c85071e397c1a5833281230244144412590e2076c6c2409187f202441f783370a2e150c09283d711360b3c1a04125812226ac19b85430a26145c09283f907860fbc0f8837100d635321b8c1550536275c5ab834706ee22d404c8a5b17760dc44ea41f18a2e26ac55a866d01360bec17e83d503e2229c21c896312ce238447187b3206a20cc32f4337812226ac55a812507f20f0c0aa83ef013603c42a68497094e108c03a806d066e217c44d88b50f6a2d3c5ac8d5d15c2232c1ce812d1a12195c5268a6b158a07dc0d8843d90520d8219bc09107f2026c4d583ef07862ad42a68337092d108e0aa829b13ae2d5c45a885f066f3b0c0f8866d084610dc17e8337114e10e44b1896712661ecc3e585c688731e5c5ef85950dc110de6668dea8847257c19784c507b90f0e45183c287f304940aa8091035a2aa44eb8b57116a217c1e1c9ab1f72125c49883c317be258a092c09107de26ac1e8854d092e0d8c765812507f2226c66b8bb307b9049604883ef13560f442a68497024a3f2a1e8c517058e0fbc1cf83cb07a200da092c12507de026c078813b07f213b428b854308420b1c211907702f9108e3b8813b10da27e464b8cc118963aec16d8b3112f6000437b8a0087f30fbc2a6849706c60e7c164832f1baa048a092cab507de147c7dc849706c624c47658c0d1c662642048c09b135603c401581391c0e27ec4fc89d71aba325c5ab8091024a05543d0837f1c3a22d41c28b0d10e20fe427685150842332c0ea827104d21c3c375877287f321c43be866d10be0e8e5d38115062316541bd412593560fe46a78d27074614544af84c51bd902460788e0713ae2d5c1b489f9198231ac09c802b063a) (ReplayFast.packedGroup 6 0x1f40c289d716ae27e466082df00661e740f8885f181a22cc3da815f1a4e0e7c4b3831d05b20d943e5800f0b8600442be83cd0c72291c52681e515360bac5fa41f187d20236046831d1a4d00ce1f4809b1a4e0e7c18e82d906ca00cc2e341b58dd6203c0aa82b10222046c4598bf90dee1fc201dc8a305a100a600a80f1005200ec0c586fd0136122c27e8a7d07da1d543ad8abd0dde0a1c642836680770054014803b01e2122c4ae84fd07da2af462f81b502ca10244d3866d144106d6407884e807700ec014c01501e200a40c581b503e2122c119822b0ebe1e4c1ef8cad163a01dc03784f911962f9c6ff81808467122c0c580f10a82347c0e3422b8cde225426e8d3883e71d8c27f8cac83e3235c01441b5831603c440786fd0136122c04581b5030a0b540c0806f03e2150455c8abd17d22b8462f824904c2103c35c88b683e303c40c586fd013606d40c2806f03020b5440784d9099a07c45f38d0517ea02ec0f982bf02ee103c108cae5022107ce45b8c43169e377457086a5023d07c6245880f0f3213e44798abb035e32b44c786e50dde05dc3aa86c5123506d64078c8513ae2af458b8b5707da1e4c4b888b68053005401488ab134e069424581b5050a01f47dd8e8c836b00a40d2801509fe0fb455e8c85155200a444a809081df399c5fd40a39836361a014c01501e200a4045828501e2152426c84cd0916203c03e8db31a920934433886109f2025e0bb8cf28117122c40784ff035e0fb46a487b702ee057c55e807710ce32140458bfa8053203c078809b135639fc247807d1b660c141ba8185049a217c433886105be0fa44fe8177153a2a6c2d48a1d0922294c523832b05560e7c6938365144a048c5dd8011119e0f345a19006802b03c400a8029012e03bc0c580a3214636146428abd162e14b43c986e50dde1d4c57d8be71ec5028e077818b005203c462680150052025c07781b507fa184433780a303c72234443830e836b13f40c580f109ba3f3c84e88ed1b2e1d543ad8ab9025e06d2051c02901de0054017866f012e13f4078818b0c2217142cc800f118e02b405184dd1f9e42744768d970eaa1d6c55c81b5826a110417740ef802a22ac014809701e203bc6dc84dd02d236145a58c85050a2af46ac4169934e41a2077c029012e03c400a88ab004e0a14246895d1366024411987b5134e338c26e84fd1ac62af46428ab90756365c5a38581025e04d47278a290cae293456281f31aba2fa412581a103460b0c2af8389069a0e92048c8ab215100a600a812503160fcc04b806301e200a44cd80fd0ebe1e4c5898be902d2093c048824b03c603ba0b4c2a5024903be0da80ee81230fcc03184dd01de024464c40ef849e3f2419b88bd05922e72014c015161200541f98053024a062c04b806301e21d7c3c98b13163a2c5c5888be9119629145768c4b01de231442f8c990f6a076c1278029049605a40f1c793163a232c14586fd03c5076e09d84ff155636f40be863d1e460334020881b137d03be00a81250316025c1f980530ebe1e4c58e88cb00c603c4554824f005203bc46281b5993205a60d582cb173903be3c98b1d0d020a2a014c3f309ba03bc0144125915604064d38e8a81fb0fcc83e4097802a026c0e78e64812303ac5e7405d81e2062c5f48249026e04c45fa8b030cae2fec5138ac511de157c66c84b30749014e44a866f17f900963368c5c802b03c4012818b00ba0244029809715722af45f48c85049609240c28181002a02dc09a86fd1215025e07e815f02ee025c078818b11ae14b419c853d09de34146658b25070a1fdc45b8c43169e2d645f488cb0492060405b81b481fb03c40c588d706de06140c0812f026a03f455c8abd17d22b8462f824b02360dfc0118bf481fb3d8c29e8bf5076600641914053812e03c40c588d700a6136407e817702be040429684f508ee2ae455e8cad1a922fa464286e50dde060480f812f026a1c3c2948244820303c40c588d7099a136404b805317ce34146658b0d164a0e143fb88b71b62310c5a78b5917d2232c0c0812f026a1b9429487750e1e091207ec0f10316235c1b78185030204bc09a80fd0a5a2ae437e8ae11216006408d40fd899a13645f38ccb17ea006408d832315c20e145a78f7a812f03c40f888d68123062c46b886f09fa02440bb815f01fa136426680cf020214b423b8ab7195a312c37780968203033c6828ccb164a2e243a087f7169a310c62587551b7d03f627e886f08e61fdc37286ef12322fec59282871bba31ba048c86f03160c2c45a875518e501863fb880117f50176012818b01e2018402e8611012203f41f3821103b600b6115802d068503f607884dd02aa03f406c8ab9157a2b846428c5f0222060431688b4812301740308025031603c404884dd02aa021406c8ab9157e2fa46ae8ae118aa09241c781110f261c3c25a8ff681b3137419c853d0a8211dc71c84b3096230241244091804a18441f380911ba6226a048c3e700ba05a401281db0dfa3f24050839c810b13740aa808517d235745708249071e044425a87131fed021655c8b4f010a10ca02ec025031601743b08cd115510176030802506120f9c02e88a30dfa0284048839d0a5502461f38ec30202333400782c9086d01760c580f10ec63acc27f8cad07be2c4c58e86fd08ee2fa45708a4518fa))) (q (ReplayFast.packedGroup 6 0xa3c0cac4fb1ac62af46428c5f1c0e41640f580e100da393c4e6837f02d21fdc0b7408b802a1d1c03481e10116267413f820f051e203c245807d03063f5c64189fd190a275c0bb815f09222af45ab87fb032a0fb47228b2508523e0a045c01500d2078413f880f091613fc04583ed035e1edc0768abd02ee057c4338c8517f60f1468490b083c3005414781e1002a09fc10880f30e8e267410782090306080c1f3852b058e0cbc596421183c2267400a8747041e0604104828e841f04ec012420980d212340f0899d002a1d1c64289d7157a2d5c6b18e450a8213b4278803b034a080e1f38da91bb230cc4b3896305f6023c5d6823104a60d0c1658399181a0f720d2c1550f42135c0d288b483c300540f0827f002a03b40708069051e07c627f8d63157a321462f819d1c9e1bd20cec7410339078600a827f002a01a414781b589fe12346b18d49157a01d46428c5f03021d04684819d82d222e445a8801041105a60bb815f17f5023604682948177202465040b784320a1a046cfe304f901a604d801500671bf414a40299b3e0fbc1e881b2802b0054019818b00d2122c37e80b701762c743c986e50dde02342a0852d00520c1c5f3408d81e22ae455e8be9190a0d9c0c282d503020a1c037812f0e1e10aa014c029011a428a05bc029011a266c03480150916224c05b8c85157a150426e8b7e816f0054014803300d2122c046816900de01dc4cd80b71126062c07881810262328c5bf84dd0a822ae455f8be918aa09243c9870f1ffd05a6449899b1f762dfa05bc18b01e2028c26e854115722af455f8be9190a315412481810f261c3c37286ef04be407a046c069002a203c04680bb16b2103c45b8d71016d02ee24580f1119631f41b38340816f122c07888651db22c943738c4f0681023600a880f006601a40c5802901e2023405d80b7142e21a45ac8c431b62232c3ac875300ee01bc0c08131138902ee4078177081e09345a7807700de1b943778ae1067a044205bc80f031603c405b807700de02ec5fc8bfb116e057c5a78ae1051902ee5648bf5026207940c089fb15c2047c377855e816f06d4407848b031603c40c283df1b6227ec4fe8c850eb218a43a98df715c2263c55e8241023e1abc143408d802a203c01980690916062c01480f1011a05a403b806f033a06040f087a5016e2974531849114c22b8462a8b5115762ddc3c988b706721b9437787db1a36246c08f88dd1e56157a05bc0f1002a00a4019818b00d20234245880f02d201dc037819d030207843d487a5016e22dc3db8b5916a231f44c785410672133471c87cd089e07c419240b781e200540148033031601a4046848b101e05a403b806f033a06040f087a90f4a1bf43ef87db02960c9405b80bb03e22dc45bc8be915c231f41228111023e0ce41e686b108fd07c60788015005200cc0c58069011a122c407816900ee01bc0ce818103c21e9448d86e50dde10c446e8b5f16ba2b24525855f079a0b1420c80d883c3203c245820303e22ddc62f840f03c222da101c80f041e07842078b590dca080a107c80f116e310c5ac86cd040731f412041f1901e246c37286ef03e205dc20787c3169e2b8408d41f183c222dc6218b4f1a362b841cb815f0221078675a815f1042084445c419d901e122c0c589fb13fa32144eb8ae10922263c55e8b5704c20ce4086840f116e3ad437787df0fb60c944c0891a82d306141268db113fa275c0bb815f09222d5c3fd8eb4811b203c245818b01e211ec20788b9116e057c75a87df011a01dc0ce8d3b1a622c745328c7d02d1067624589fd190a124455e8169864a15047c48c26811b06147c887fa80d3235c019c029002a03c401981e1091607c4101828500fa05a409e8d8513f227f4635849117a6023442f829110aa1ed468880f11b0a27e4660813d09b213346828ccb164a01a40dd83010c721b2c0ce408d81e20054014899d006607840f8808d0407122c407828500fa0c146d983b11a9107c600a81e1006603c427d8ec91c0d0786144801500660784455821f013601f42478029133a03c409c8a211c5e27e44fe89d718d6330424886eb17a607c4552885f0522140414b87b50dee2bec12b8b8717f624a40b8835115ed07c64ce8c250a8a0b3a0f0c09b00fa123c078880f1c56061418289fb13fa275c17182e105ca2fa450e849116ae22cc0bb815502be19ac5928bfb040a284c37b86eb03c22bec10b809783f20912048c24901c60c7c7fd80d30711023645586ac806700a40198893012100ce0198015011a06d4142880f091603c403e83051b6615246a4824d0fbe218c26c84cd089e025a0dac80f155232144eb8abd16ae0fb419c8f89081e22dc27881a59bee3412046c033002a122c014899d01e21df401d84ed1a9201ac101837a806700a400a80f10136069428f848f00fa203c73f8185060a27e44fe89d705be33042488b570dd60cac01d813b006607e41168287011a217c60688b30f6a057c1078b250fca18e2046c09b01e201f40c289d716ae2bec0da83e90556023473f41b582aa0ac45fc88b2806700540d2880f013601f424780f1030a27f4248832b13f62fa401981a115bd00ce01480f1002a026c0d2807d030a27ec5f48ae113fa275c5ab880f091e1244195851f007606d4182899d07d2069473f851f007604ec155809b01e2) (q (ReplayFast.packedGroup 6 0xb7c63583b8825f00543054125820a01a406e801501e6049427d82091b0a2d2c64284cb157a14b409782f08413022c08290a2824b03cc082806901ba022c00a827f214636146428abd162e14b40d984691ec5041600a80dd004e182a07ec393071205c41a68d531b7d037604580fd183633fc07e808b024a0374034810507da2af455f8c8518aa0b54107875f03560e1c372828703d705fc09881371945041600a80fd011636d460d812501ba01a40318a5b1b520bec724834308e20b2c29f8c99157a231c642866f15c61bf40c085a101b63f2a07ec125011601a400a80f301fa04141048d49176201f413c4105811603f44cd80f3024a037403480b7020a04ec1048cab030102de1f68abd157e321462a8d3b016d04163378e8a81fb07ac079812501ba022c0348763020a03f409d857303021b9437784d713f2321464b8abd162e344c7c482d70f25041624583ed03e62af437286ef03da321408242199336224c5bf420f983641f2104c8931336122c1f988c4824b04940f5c0dd002a0722092c0dd011601a427f8be513362dfc03484f109ee13fc04580f3025e2af46428124825f03cc0458069006a2a3c1088b1d119604960c0813b214500ee27684ff007503760458125002a269c147807d00d209fc24580dd1ac6352455e80f3190a32f405140dd8116049400a88ab0e8e269c147807d00d209fc24584ed09fe13dc278803b041e369465e8c8301e627ec4fc89fd0f46135c5708cc109221d4477e8d05151e1bac05d86a1158e2b3c57d829703f618dc3ee8591164a00040b881b0811701a400a808b01ba08645a78b591aba2b844658a4518fa14b41048d630a7e0fb429e8483025e13ac2568279027209a4703905903d60104070890a84330374045801504061bf410c8abf18aa084413c4219802a01a404580dd0406082437e852d0a7e14f424181e109d612b413c813904222c744658a451c0e416413480410789084637286ef15f607b483841e182aa132c3d081e0841303740458069002a13ec0e4420386fe05dc0b48ed9074107863fc88b4825f03cc0aa84cb053636140c08a8f1a0a04bc56e8fab0032005c08d811d071a07b470241a5834a05dc0b48bf9074106ce62881ab83da2eda016c3e7005a3f22086c8b9116a1fdc40088630f55037606e801504f21bf404540dd8116043407680dd1fb206ac55f8c55016f1b9405b41ab81ba04ec09581ab002a043407980db03c201a429f83ed043211c40508d9f094e06ca06ec1ab021a03cc07680e103c2022c034801501ba060c1048abf18aa080c0d7817f042108260d58015021a03cc07680e103c201a41f68203921600f46d440dd8356005408680f301b60784045806913f2321464b8c4b157a14fc1f6853d043202841f384af095a2f3c06e826f181a080c3b0852b048a0f540e041ab821a03b40458209157e315437281ab1fb2099c1158d308357082455f8c55157a317c00a80690116078408680f3035613fc27680db0406203c0bf88b9042308e4698420980d213c427b84ff09da043407980ed002a084409d81331fb2342410f82631f0a2964245880f046610b4214820884230054034808b03c2043407981ab09e213dc27f84ed01b6060c101848b101e05fc037854104c60f14216842914b2082420788b717f208c2104cb5916a229944c78d410649080e10f867b042106ae27884f709fe13b44fe8c8513ae263c55e8b1716ae1b941048761070e1e4c0f6823915f6069645c88b510022fe2086c1e1011601a400a81a503020614095813b00d6080c086825f0a7e0fb410c8471094e06ac0d9c1b3048906ae1f3889b03560d1a0d9c3e7036614cc232834684bf01a404581e1034a06040c28203021a01ac09d812b002a2afc62a86e5048242dc1228d3b016f34c40f680b6848b0f9c10f839d1c69090655f8c550dca2af462f87631d6606741c381ed15f508667c4853f0a7a120c275410d825a04cc0aa81af1216006400b810d0996414429e410d82aa04ec086821915723574570838d023a046c0f68ff684333e243c78f84840701a404581a5030204ec0c2801509da13fc27b84f1216e080c0d9848b101e34ec16a82631a12086445c88b702d21f7c3ed8233157612444c783250862246a119cf85085208c210cc47b03da08648504231901e122c10488b9116e2de40b48a650fbe0c92101c26709e204341018abf18aa1b943c9822b870e07b4143410d825a3f6400c80170219080e13184d71f0904360aa8a69021a2d3c6ae8ae1071a10f408e410d82aa1e8408688b50fee2c9441088231c5a04720d2c08b00d200544fd89f9190a275c6ae8ae1192e312c55e8b571f121b940d2853f07da14f4241820309d612bc25680dd0746087c09d8ce6843f228c0d940dd8ec60372101c1550f42043426588b50fee34141018b24834b022c0348c85162e1b9455e8f8913ae2d5c4fe898f03c2005427684ff09e2069410487610dde1e4c0f68afb151e1084108880f081e2fe445b421187ce08445a08da88423303422b4209914606cc245880f081e150445b88b909d610b40af8aad123506ce1f381b2834b13c427f8c850dca2af47c489d716ae27ec5708d5d02aa1e8408688b50fee080c5928eb5034a3e12101c821104604441c781ed0432135c34241e181160a9c034408b802a09fc045801500d2) (ReplayFast.packedGroup 6 0x5f402083e08027001c02480f1002a1384815800d00ba045c142848d011614ec55c8ab7157a2fa45708c491896321412580ab031a068c009806b14b605f40568137139a2b2c2af811f023618ac79182b680270ff4009833f049d022e00a8285091a22ac1fe84e1022e03c427684f309f2004c035809914b6023c04988bd015a0d9471183db19de319c198885f1962031c13b81d103ea0df4360854f0116286c5f483a50252318a045c0f10dee08140cf81a11996105c682869b144e328c0fd8765074a04dc575863a802722ac04588ab0b8e17141fe8c99131237d42b6856900260d0c45e8e230246019c0638e2480bb005427080f10a9215cc14240498092001c02e8027001a02a2024c08d001a001c00a805d09fe1dc409d80d5051e123429d8ab9156e2af46248c971982312c6428aab1e46074c0eb81d501b201ac52d817d015a03b402489cd203218da06cc02702761dc44558c1b0b8a15f4831863c81ab04ec3b884ff0916359c2b98d2b15722adc07080ed00fa01bc6248c9718962c0c4e68aab04de3c8c51382b71546088c20a84131f3d023600688ab000e023402e80271a1d02a64558d0e811b005426d84cf001a001c02e808d051d028e6828ca9194628140e9801a811b123409d84ff1ac634ac55b8abd00da325c6428aab030207541e28a8e80bb003413f401b836e0812006c007002a003426f8313025e102c14d400d800e00544508191001a306c051838316262c7458b8b1117d2312463e8c4b003603c427082490152023427984f91af2035402e903305d1017600a819107062c4c624818d17d203c41258b1118962b8406c869703f60174011811e81b304c400a819107062c4c624818d01e22fa4124824b1622312c4058c610d2a06a402e40d581e200546438382811b0644270818d0ebe2284791853b1d3611dc06a8d7911e2336200dc01b011a02a6003801511420034051875f07062c4462584ff1e462c5c5768b1d18fa29144658b131892306c0c8818d0a7611dc6bc82cd1b7a07f40ed408d800e0054450800d01461d7c1c18b111896006c27f8f2302762c745228d1315562c5c5898c1b0322133c26d808d01c203b44548a2714ce088c1ac86990d2e24840fd82e9201604241e9408d802a001c1c18b1118962c5c5768b1d11962c4c570817d008202a200dc007002a228400680a300361bf404640d185f636a2046c0a1011902a66bc875f032233644bc863d11e2250c0ec408d983636a417d81631682070464c8fc880370e0c58e8c7d1196122c1f682d50a821e6427984db03d63412006c007002a22840c8818f09fa14fc6568abd0eaa1d6c3af8c850cde304437782d5050e3eac0bf4007802a0234003809b001a22ac00d8289039e1aac18984e9022e03c409c8ea913f62fa46ae8c490492216c17c8f2d0dd61eea00dc9a305fd003646b8007811a03c400a84e1001a2684455801b000e02a444980b915722b040f340b98626045c5f48d5d189235ec0718c5b071e0be414186ec81530c4c270811701e2356c4e98ab9157a2fa46ae8c49190a092c6bd838f07260be479680a90dda38246444007802a006c189800d1342023408b80f1000e224c29780d9199e2ae448e8c4905f1001e006801b1342023400a80b720d203c4447831309c2361409e89fb000e0eac5f48ae109ea0eb205bc31309c2045c0788ac115722af45f48d5d18921074642824901f20be47178fab0e2a28a4440401b801a023401f801b008f22ac4d08da4807f22ac4d08c108037005427080f11ace2af46428d8502c90036046801509c2045c078800d062604940978181030a155c00d80d91fb23e1200dc03f0626138408b8ab917d23574624824b01722a44294400d811a0a9404682a9002a023405b852f1126083c00d80d1001a0574750849b092a031200dc4e1022e03c42458d67008e071c55f801b00de01dc62a83ab195a1bbc5d581310eb22fca05bc4e1022e03c40c780470a82006c55c83ab195a2fa409e82490dde1c3c372901e811b023400a80b7134222ac13f828f091a037426f854115722af464280a9112607240f3c3f317f907260798e43051d02a607983131aba0e4c1c78c490272216c269834f02f638bc727806d00ea2e1c526897f0586104446a80a912ae1c1c37640dd915626846d289a1131612346c181e6816f005406e80f309be0c4c0928893025e06040e4813b0cde1f2407984df062604bc0c0848b016e099c17641ed8c561e4a097c19113f632146248abd12ae245c2a041258626137c07981910416150455c8abd15c232140888d85030217243378c2515d1037606e820f01ba00540c881c902761d843c98b1d119631f40928c1b025e14ac1638dd91b520e7c6938a5b05f62d4a097c89303da04bc60d867b1b520bec7248f05173a128451282cb163d07b660d8ddf011e0bec5a98f04825f306c0508da905f62d040e0835c824b359c1f6817f020b136c13140dd802a06440c781c9027213ec51f8cad157a2afc3b0902d190a31543378d3102fe022e1fe88c680d30b4c693401581ba022c0348015020a049409781ed11560a3c5aa8db883db01a406e812f09f6082409e8761043e3c442458abd195a321437286ef03da05fc143421f81ba082409e8125011604144cd83fd1efe012c462868d01b6217c1658ecb0c2206041a1834b13f2)))) (q (q (ReplayFast.packedGroup 6 0x1162468541020a358a021c0ff13f632145708abd0222089c02140198082001c01881950026005407f8181190a275c55e8b57044e22e445a87f710023ad400c804383de087412a4031808603c4018400d923e06f44a789cd0019010e00a8007008200c4732811701fe12342708541038e2ae455e807500da2fa45708c49190a317c1248111031a060445a8a31017e052a00cc18113f6275c5708b570222208445a40138026010400a8007003200cc1398043022e0a52019c0f10065010e09d80ff04e606044fd89d711960a545f48ae116ae316c18a81110bca22d440081fb1bee2e14489805c803b1a942af40198026399402040138082001c00a801303de087400e8801003204ec04680770306060466e804300ea038411b8bf9139a25b434d401d891a03fc45c8b5916a2232c63e898f008615046b184cf09b6252c54784531235006600a80410dfa0074009c041091a001c00a8013008a06940218c85157a150404684e10061004e020848d000e005407f88b9169e2d645a88ae1119631f44c78cdd008615046b184cf09b62a3c229891b0dee1bac4a0801901c203b44e6833d0025006608d8111030a006419e403180620102022c00710021fdc020801501fe2d3c5ac8ae1119633740218bfb0376044409080e101da273456586f70abd010e66e83c51c05010600a80410322045c14740418082010c003809b002a03fc02286970dde234c352806f11722d3c5ac8ae1189231f408d8121129e089c070882513ed011604d80ff008a01bc45c8b4f16b2312463e808f122e01f42a0408f8136255c03ec4e1051d01be04d8919122601bc147404581fe1b9402288b916b22d5c63e8c55044e0cec34d40458dca03fc3fb88011226011419d8b13163a312463e894f044e24943d5404581fe1a6c1438227164a2ae455e8c4918be253c40f88b48083010c003809b0036005409d807d011602340c0818301c203b44858041008a01dc04781ef043a08dc57f876d0c6d023e04d80770132380403e808b01fe023c45c8b4f16b231245228c7d044e2e2458080930e021a5c4698957129e133c49640939712026470080ff0d321db431e827110d213c43d5892d1785023e04d807701321fdc4008913011e1a5c049409990c606ec31c409381fe1eac582822717062ae463e8c4900ba133c4ab408f922620043fb809b00ee01f4045808f0c6e1db43b38afe80ef03fc5788cc118fa2d3403b408f83f606ec12b87ab160a1db41138b83156e31f464b805d09e209c2046c0ff190a275c55e8b5700ed022e0c8907280fb03fc58e8b1718fa317c03bc2270219010e02180f104f1010e021828480df1384653405d81fe2d645cb88b5129e21b44964043800e026c00a80ff03221b94377804300de22e45a78b5916ae2b8463e8c5500ba0442037c191013603fc3fb88011232244c037811115ce31f445d854080df1bbc37281910d8e253c5cb8b9518fa315402e4043802a0644003801b014203fc12d804311722d3c5ac8b5715c2232c62a811103da0602021c7f71002171c12b854f02220c8c5708bf9162606ca00dc007002a03fc40788b916b2006c03e88cb0dfa010c16a818500de03c414a404380361bf403e8007002a03fc40780430499006e00d80f1002a001c04d80ed04f201be07f880f11722d6463e88cb035e359c26d82631fb205fa02ec7930dca1c2c34d8e95203d006e00380150036026c14280ff101e22e45ac8c7d119634ec0d781051acd006e07f880f11722d5c62a8b5911962d3c57081910dde1e4c16a818503020444372806f1a35004e565838a801b2b2c71b400b923e24842ee4007800e002c73f80270d55002e00688ab0026006c0058c588093296c5e0400b8036002c0068007004e366427e8027002a0c4c26f80f30a722ae45f48d5d18920e4c0248117083a03d412582491b423fe40584049804e09fa00dc04909160054005831309be03cc006800715822ae455d8be91aba3124248839301f20e3c158805d0036045c12480e309a240cc2c980d30ffa01bc17583288037001c00a800d001603cc26f8313091601245608ab917d2312455d8a1d1aba0e3c02e84ff07260ac407c829f157a321455b8c4b00ee03cc03e8e2f1fb23424504801b04ca0754682892306a603ba03bc00d051d017613f81170492368481984b50179012600a800b001a001c01380b704fd004e00a800b09be03cc00688ab000e004c2b98d99002a137c2a08ab915c2005418984df01e609fc08b822f080e046a009c00700160034455848b002a0c4c26f80f30a82071c55c8abd18fa01ac03b806f1aba2b8464285c50b8e0e4c1c79025030215f42a782b1062e0c845fa836d023a07bc10e81bb0c5a2fec6a987e68017002c00688ab1a1e002c009800d00ba005402484e1022e22ac00384fd122a2ae455b8abd17d231246258c85031a03c400a81170496068c0558249005e178c00780ad00ce01ac0bd813517ea320438786c31841019e2f183fd1b1501761fe88ab01423e542f18d288027002c00688ab02ca343a005c0150092138408b80f1001a22ac003805d07fa004c27f800b091a14ec55c8abd17d232143758488801713fc078902b01423e542e3808b0a7611c475083470692002c03382cb0d3a042a045c0f10ee204ec27f8e6b04262ae455b8abd17d2325c642824b1556) (q (ReplayFast.packedGroup 6 0x306c033853709da13dc66683e302da00f403781a7056615741cd826280df0004022809b0082001c0408185190a2af453d88931836204c24589fd09220ca416f89f9192e2b541958d6f0086019c29b84ed199a0f8c0b6803d07ba0d2c09d89fb17d201b421782430496085c109822d139a1ba434d406d89ee098c1498ca303ca26f2033c00118360b7c155800710260204022809b1a4e0e7c18e8365024605b400883e309da019c06f8c2714a61e940e68e8705ed019e09d800708aa0b9c1348271042e084c3b689cd00c71bcc34d4043935a026c44a86731b4a1df426e853709da2e9c67e81150f461b6c5ef404180020fcc02089a71966000402080430276011404d89a709fe23b4000804501360fcc0318067092a0fcc4628ea101d632c2033c00107e6107c1b18fcb073e03ac4af84c10189010e4d380428083000402080e880870fcc1e04041808a010c04d84ff000e045c270827502761dc4735821500da3a6c23b806702fa27ec4fc8ae118963c8c020406d89c2001c0598ce080cf026c23b84ff022e1384003807100f240bc82940659836018c7cb405983f22bea02ac4f1099e14ea021c001112a19cc3e440419a0a332c59282b7007306ec08840018002001c0228478805703c41474001809200042458007010220347be824d030a35240bb815f13fa275c254849116ae1fec194832b0f56113c2148cca803723cc0158dc48003012400080390036011413c4039800e20340328abd067214b401c89d716ae05bc66584ef099a015201cc52d000e11ac15a8f62803700040248007101a2d2c703813909f601944fc89d700b229046358b5708ee120c45b816f10d6273c66584ad095609a41da804d05e90006000800f800e01140574001800e1be4022801b051e01240038185190a2af47c489d716ae2034126815f02ee36c4000806d0092001c0c28c85157a0ce47c489fd131e2b544fd8be9101a09340bb89f91b62011400787dd0fb61f7c2d986a50072069c11d86e900820924829853d04b209741284041899a2f9c801906a8003001c0c289d716ae27f456a880d0436019c0ce87410002000c179401b808a0a3c003807900e2011402486f30dd2006c4fd8c8517d22af419c8f89052601042668be72006025c57d40418a7a090c278900280730ce42a0891b099a2a1a00dc0070dd21bcc024880d00f2006c5ac88b710be019c5bc804102be05dc01c8071001e010c0c08aa91cbe2d74143812d1a123ad471a81f9042e1f6c210852904c62374818891b08ee2f9a036cb251d6a00c47c2401b800e232c63e8fe503023e2400d4067809213fc020815f02ee1d040ce8b251a1206041d58c8509b213340df40418092001c4068571117213642668b59119631f40218f8a802b235c14a400f8082003c078801504fd003e00a80490082001c40680ff1172003c13f4049814a001a00ac0ff000e2034022809b11722d6463e8f89002a0384076805d1fae34247ec804880bb3e2400380711566328c024cdcf1f090056022809b000e203407f88b916b231f47c488cb0ae2010c00a40458dfe001a021c007030204b43bf40418df2001a01bc24b07fe046a019c3650f9d00c626c84cd0053332c68287ab1bee00a2016c13103ca18da015c9750e1a25ea014c15f11690076127802c803734245f3401989be0e4a00ac4cf09b63412009c66f00cd003e27080ff022e2d3c5ac8be915c2312463e830d049204444aa8c350a822a4405f84b90e2a111c630400d82c22a0a003c0310026006c003800f003200ac00680db01e603c4014400d803200c40098041002a001c07f80430cc617640c08185025a01d47278b030cae067456c8ac5169e2b8400687a7003a17740198110803b1a5c0f7892106ad003600380190062010c0c28041030204b4727819d169e31245708d5d0cc601d432b8ac5149a01ac01580131cbe003c00d801501fe06c400e800d006d007601880070082010c331818500ea06040968657158a0064727819d169e2b8400a80ff03622fec70c801d03de219c191403787de03fc41481f70bce00dc0838343079e012408c8c2e801b045c006811a808700c400380190056003c020801b002a03fc4fd89f913ae2fa46ae8ae11892325c5ab88b9116a1d040ce880110be218415f8ac90f56293c0218003025a06c405f80c103d202d40fb81d7006e081c57d403781a200da021cadd000e004c020801501fe010c08885dd1242244c4a7404383de00ce10e909a8033003c0208033001e00c400980410dfa19b44d2877d00322ea40c08e07025642dc28f8c290cbe33bc41980d704d9006600a8013001e001c02080310dfa0a5408b877d0cda03fc4fd89d717d22b845ab8111023622e445a85c910421fdc400806110be197c32c8eb515ba16640b580ad0bba1a6434b87f0801f00c40208007001e06d407080ed03e1003e00c80f1002a001c020803100321bf40ca801b01e60f9c06d801300860114095816102ce060c00782c9165a0f9c56140458efa19b41f388a30cbe198471a85950b32106c16381dd047e30bc12983650386003a021c0ed01c212344fe8c85143a2af47c48d630a8213c426d8a8f1c9e028a00cc0130082001c01881951146005407f86fd0cda1df400c812b026604b432f85c9008617640c28075139a2b2c0228ab9157a2b8462f8f7b0361) (ReplayFast.packedGroup 6 0x2af40fc822d18be33240ce4029800600a4038c0a5020100a60148063858e025403b8d4e805303a40168003003a1dc44368029000e002c04a80ab013e010407080bb0a76010c55c8ab7157a2fa464b8c4b18be0334680897b12f222bc479817702be2c145928b8300e2104c10a892700c620bc06d805c80e300cc495821700c5013604f80c70bc60352014c02d10da001c00580b5008203843b884cd09b214fc3db8ab7157a1fdc4008c4b18be3dbc014401d80e2093c026801c80df0b240484043813e0254019809100de0b2457c80c508be1282019c09f012a017406a80d91e863922016c0ad017600b406a86ff0bc500b603a80951b3e031c5e78de3010e00cc3d9400b800e13fc05a4003805a003c26f800303221bf400580448007003c00180b50082010c05d40e1891a02ea069c0e7069e0e3a053c1410c75016e071824b0492400c652805b0286327a02dc34b010201d444a80d30b2633bc0e2803d0fa6405a005c76309fe31fa001c0030092002a029cfe31cfd002e0208003805a13a4053805b01ca0384072800b005a016c0298ab900060112072c05b1cfd029e05a805b822e00b427480fb0626003c05384ff15722adc02d8be91aba2b8462480531896038c125885b023604444ab826b0d6617747058add0ede3202029c117005a13a407d83131aba2b84624838f0222368417c89231fed002e005804900a503866cd8ab90dfa1072005c00b00a61bf4022400b80a6003c01680fb03220384189876300b63f3c15e8b1317d235745708c490496038c268819302220be4548802304d63fdc0058c150721014e05a8041001e0384016831301f6045c02d80531b362ae45f48d5d15c2312412580e3000a216c088895715221f140108c1e80a7003c01680e500a603a637f80ba80a7225403a8095015a027c029802f0132049c3cd8d9081cb045c01680fb0109038601680df89be13a400a40dd938e084c5fa40098012035405e805c8003000469e40d98002388206bc00121110356000810e81a300044f540c780022212062c001097d022600080888183000468e40bf8002251205ec00102ad02ee0008186816f00040c440b580022f82059c001022502c600083fa815f00041f5409d8002027204fc001013d02b600086748157000434340a9800219c2052c0010d15028e00086888143000433b409b800230c204cc0011801025e0008c3c810f0004043409580020fc2049c001080902460008900811f0004460408d8002054a040c00107ed01fe000822080fb000420040798002303a03bc001161d01d6000815a80e300040ac406f8002053a033c0010205018e0008c1880bf0004616405d8002066a028c00113610136000808706ca0fac1ed8331136101160008280805b00040168a0300022f84016c02d008a01260008d6c808b003c016876303221e4c58e8c7d014d00b600089b70002061c37f800f005a010c05481650027000404f80128087138408b84ff091a14ec55c8c49031a2adc62587711e461bac106817517f60f1c0fd8716805b00b4020c001136d00b6000818701fe003c08b86eb089900ae000811701b6043c01e8908804f03945fa40198002027c2e2400f81361bf4003c0010539001618980188007137c6b24001801e0004003802b0006020482c8c85157a21fc0248045051e000c01580070102204c82c89fd0922122c19482e3027213ec5798d5713f2325c5f38a15000a085c3748e3e800b13ec09c8d4518d209a2001c0070df200ac00280f31c0e321455e80031ab60122002c02b004e00044d08ce30092001406d80410006013407880ed01c200ac27d8139000e017c29e8af1156e2af464b8c6b190a3a8c65e8ca3139a284c02180631a8a28440ef8711005a21f425a88028087104420a8042809b00ac27d8139000e01fc2468af2800b01240158b4b0007001c37c800301e203cc07680e101b600ac013800113420a546718041099e136c0218cbd1b0627e423b8c9718d637ec6828a69000a328a021c02b09f603c407980ed01c204e4003807100ba2acc6518ab714d62a3c5148c9718d631ec22a8a1104d21d9c111404187fa0142001c0070df200ac0138001008a000c020828e800700ac09c8045030227f456a89f918d6325c01380011342338c147800107fa00ac04d84fb0272009c00384e109b213340b98f7f00960c740338043083e11145f380df1a0a332c50a8a5314d200140268003034e31ec2ae82f4800b00ac27d8139000e001450880638ece1db4031404d813613ec09c82930099010e1fe8f7f009624c4021895f1a6e0252033c00107fa026c270802b004e3dfc025831d02e6136427d8139000e01ac03880790086107c2228be705262854026cd45151609a2021c3fd1efe24c44af8fb0800b00140268c7a8083268426e84e9080616ec4be879d12c500ae00386f9008a00ac00386f9008a0104147402d800e01e403886990afe00b4503404180820114152809a8083011404d8001000e01040408813091606144fd89fd190a2fa46ae8ae109222af419583291ade29ec021806709ba02ec24282af0a6e13c427b8ccb151e01bc17586f30dd21eac57d81f9063d01be04d84dd01220a4c11690030485019e0008045013601040038081030a321455e8a7b1126122c6b78043102627f4248832905be0cac56a89f9192e))) (q (q (ReplayFast.packedGroup 6 0x1c04f805709f6018c0aa804101761b4407d84dd091a2ae455b8abb157a35746358a1d18be3cbc70e839300a600a445882ab00c21fdc1a48343164a0b7c22f83bd0942050c2108bf51a0a005c0cf81d50409018e001800700ae13ec02080bb1ac62adc55e8c9718be018c3a8877d1dfa412450886a1042e075c57d820280c700ac025c0ab00961e8a02bc007008202ec246806302aa137402b854080df032c1364063800e02ec04f80ab00c600cc05b8de3179e01bc17e87b28097027c0558bdf0b8a02fc2cd80d500950316001852b01561e8c39f81cb214e30346118cb91a5d02f605587a2805700ac05a40b3814a2882010c95712aa234c84640058006137c18981171e0603ec55c89d317d23574624824b1af6216c00282f91ff22a4401082c3125a2dec52340a78006137c053402b81d200aa01cc003115a00e4496402b815600ac02380b3144102e600184df091613ec29c8ab91aba034c07c8ab718d631245f4811701f60be47fc89d3115a216c678892d02862702059c00709f6021c5ac8c7d10ea427c14740478006001c02084e11ace2ae455e8c5f010e011c053c0fb0171021e07f89c2805702ac015803f1442001c02080558006137c18984fb022e3c0c07d83d9127a2ae44e988010fee2fa46ae88ad10b628f201fc003000e00fc0208875157a317c18c402b800602ac003804109c2021405d848d003a03ec2a080b91571007600380bb091a03fc0558041022e138404f801d008622bc5a78b59169a2fa46248c7d1982255c4aa853b00aa235427b802b0eda1d9c464402b8006332c5c4802b00ba04ac14b863b037624b2015c6eb0055010e04f8043058e353403b8ac300b90076001809f0156026c00e8098810b000c5f54067869a0d441a78e4d02f20b72032c1f903f6044202fc0fb049609246448389069a0d3c112405386a205c41c7404f82aa30e2024c4d90559002e2668c3a8007002c02286fd0005002e00180490006062c001800f0016122c0f940198146014a001c04101d202d40078019014a000c4d3800b14f62adc6358c4b009e137407d8abb09222ae46ae8be900a6122c05d805f00ca1bac7558bf103f208b434d8afb050e019c3d281790931019e5c38303001e13fc005800301fa23fc157909080cb002c0078a7b1576017c26e80fb156e312c55c8d5d17d213fc3fe88090a12033424c8bf102e207e41168bf680bf0754100405381022882027c07d144100660748019017500e60af8038809b03ec26880e30b25006605580b5001e002c407848b000629ec55c8abb157a2fa46ae898f18be1bac5ee801901f613740aa81ff0d0622c415f886116ba1bdc46e8287123607e426880ce8033002c0078a7b15761244407848b003221bc057801b00d6022402f832906ca2a0200dc0c71b5a035200cc00b001e13fc00ac80f09161eda005c00b008a1bf405a800b801e002c00c801b009e013400a80930006028451086f9134d013600d800f00160064026804f811a000c79280ba809b005405180970126002c0f180848033006c05d86f90031006e37e8003002a024c0528d4a8033000c00a8093001e002c0518a21118e269c42f902d0032004c04681490a1a000c0c58793163a2c5c5888a4515da312c508831b05b6360431e80cd201a25e422c804f03be39d463b4019800600540078093014628844d388c7013e0a8c05980d7179e17144188c02802b005404680150dfa010200ac01500321d8c05d4019802a003c005886f0a1a02ec0c58eb303e6310c588890f17310056007800b091a013400d801500321d8c055401b90de14346b18abd18be00a455b8c4b019a2ae46ae8be90006055407d84dd11620e3c3fb835117f62c945c2801b17e207e41168afa809b20340cc4019802a1dc4005800f10de14346b18ab718d6027c058804d05be0ef40958018809b027c0588343059202f400cc019006f017400ec59901a90056005800f10de14346b18abd18be2adc6258c6b192e12346808015201a25e4479801c805305dc474401d801621bc007850d03320da440087ab139e29b417a83bd076e04fc25b835e802b050c49c400b801600a4022400b809a0194005801500a613fc00e875f031603ec26e879316262c745888be91aba2b8463e8c4b09a2038c29d84dd01f6092c213831f1e4611dc6658d050f5629a40bc8361006e0e42032c00300160054029806701660192033c0150016014c0c582a303e611c4000cea100ce0002042c0a1118d007600a80a118b1005600e860b0016007400a84ff0482358c0464015802a007600e800b010a21b43af8394810b002c0c5801d01f6021c0428e7e810f002c00e830911ad01c607d84e280df02541a1806f00b9007600e804d811a00a637e800a803b00a40058071009a00740c5875f0f262c446258b1718be2c7463e8a4510da13fc37e8cd91e46033429d88f3121e120c457817702be05a40678a15042a2f6c11a407180e20076031801c80e300a426c84cd0016062c001876309fe3acc5898b1716222b845768c4b009a21b40538cd91e4603344bc88f317ce332c5688b8900e218d4814858317ea069c07b811e80e307ec63b404d80161be4054804c8053235c005c00300e200a4003808707022d6463e800b0a7a00a400384dd0081029e0f280a6810f00a402080fb000e002c05d8d63010a) (ReplayFast.packedGroup 6 0x28c00b80fb09ba062c03c80150626022c3b0803b16262c745f48ae11892291412580e300160c7c0c982f915220c9c011892d028a22a45c1401d9ace003a00bc007005600240228009011a001c001800d00fa005c4cd86f90181005e003800f0ec2007458e8a45002e13ec7998b1715da0524180831b18fa27745898c4909c2063429d848308ee34145348b2506be21f41df87e50c79005e001801d163a31f40068219001e35bc000c0090006224c03e80170002168429283631a4e3c1406a400180120002015c18b004900360048007001a062c046402983663d8a006c009008a003c0068155003a2c7458b8c7d18be3e2401a88b5021a1e846658df709963e12006c009011a00540078027003a2c7458b8c7d18be00ac00680288057003c2458a171f12103c01885408053002404e8009002e01dc1d440278df2001a006c00d1ab50096004808c803b41cc003401580120112008c003133601fa006c871005222dc29687f70061002637e80078006001c05280151342383a003c0bb016a01040038009091e203c00a8011001a21ac37f8f1115722adc55d8be909223aac012802b003a03ec013402b80060024407848f002a00443be800d0dfe3c4455d898f004a12447558a1d15722b845f4886b10be133426c84e1133a0b3c0158a8f1512332c0168b63070a05dc6e886990d2e23dc196891b0f860532015c00309f611140ea82e10a6227944988bee804f009c015402580060092015c4fb091e0124125824900162a3c10b821303aa0b8461088f513c9009e0018ad10b1e009c012c719022e26740124027849609240cf80dc803b000c004880f091e00347888abb09223aac55e8c5f156e325c55c8be9002a004437f84fb10ca21ac207820315a22c34013858f003a01ec5fa80dd027e09240fc8e76803b123c75580270cd61bdc375805904950036001801500120044056877d091e217c00e84ed001a00cc6b4400d80ea197c057800d005609b200ec0150012004484f8abb09220074019c003157a317c55c877d0136029c027899d06210076056801510be01d4247880f015e007419482df038a0d9437f8089003500760358083006d0046247887110c621a401c801d099a136400884f704c62f9c5348df706b605dc2078b4f16b22d34570829914ca00b403280330222046c3168a5f037201cc036402d847a009c03985848023203c0d7909f02ee05a455c8ab715762fa464b8a1d0922004200ec86910c621c4247880f1aca2ae455b8abb157a2fa464b8a1d0922317c20781a5117237dc00882630342007402481f90065007611c802700e60072008c48f0022009c0168bf504263ccc1038bc8805b01ec0cf832904522012013c0f7004d00460a281d30dee1bac5de82708013001c0018011002a00b427d8d6315722adc6ae8ae1192e00240aa80fb09ba0e3c1c983af007a1f1c15c82bb1d761bac37b86550e1607e40a6403d800600b40048005133a13ec6b18ab901f613745f48011002a3b6437586f7011e2bec38c8d5e8013004401686ff001100de00180ad002a217c01b8e3c801302c404f80ad0bc600242e2402d8006123400880ad0efa005442f80750136197c016815509ba35a452b8ab9013e16542cb80a701322fb40374011802a0044003803981f60554434886310e2123426e8d6900762ae455e8be91aba317c1c787a1034a0134019c22d19910046003801510e2004437f8003133a027c05580950072035402580b705f61e5c019898d1ac21e3201cc09f002e0254224805c8023000c246801510e20254434811709c21bfc0558043002223440c68b9717221bac37b8a3918fa263c29d891b09ee2b5c47b81a116c6091c10b8a9280231bfc04f84e1022e03fc2468871012a21a44318bf91bee2a6c5648b85148e0044131853b15722adc5f48ae11892325c7968955007a002c01c403d81b603dc02e855f025604843148eba8023138408b848d084223540d0803312ae02445cb8011058210d201dc21703f201945b982488057000c44c9064803b091c12c8204802f000c16482cb058e02446068e34802b03a405a8003002e00744ce8041000e02ec246802b002a006403e84fb09ba14dc55c8ab717d23574635803b0292051c42a850107760ef41a780671ff6068403889df119e110a01dc0032145005601580070176005c4078015007602ba015c007002e024c04a80b102aa054200ec041000e007400b84e11ace2af462f808700fa020418980b90169007602080170162025400380050169005e05a80410006005c4d0899d000e007402a8875157a317c0438057007d00760748003000e005c4ce84e1134200ac00e80bb014e3622015c003002e011c4ce4017816a02cc00b802b002b001c27d80148057010405d8007002e203c01d86ff005500ee0aa84dd08e900ae0038017101e122c3db8007002e203c24588b716b22994015806b01120cac15580508057001c27b8017101e00ac01d88b716b231f46b28be706722d34660848b007a04ac05b809100c21e5c03480c480c3000c0558eed0d3e1e8c2b5875118d900f6055880f00ba035401e80611cf62f7a030c00312c6263405e403d81aa00f406d8a6505be0c9419482ab00f60e7c5fa8293069605040f280c2802f000c0158017014a01e202bc00709f6203445b8b5918fa358c05d401781d2)) (q (ReplayFast.packedGroup 4 0x84238805e800b012401a804b00a2037c03180410071000e0138003000a001c1018b5918fa013402880550049001603e8013003e0302001c0270086003c0128003000a00e2001c02501f600b40278ab91aba014c5f48ab7192e31240078027000603ec016805709a20c4c0c68f2d053e03e41c7800d00620022007c00704062d6463e804d00a20182005c00b00210016002800e8037002c00d40138016004a004c009001e002c02d406383c2003a001c0030016428a030c469001d00d601a800e800f0844003402f801600ba02fc00b01a101660078309000d015e3dc800680ab2f9c007401f803e001a028c52d001d013e781800e809b3d8c007404b9ab6003a024cf11001d011e001800b11450116004809c8087002c05440418016028201fc003130900f600480968077000c005807e8073000c03c4037801601d2019c4cd001d00c63ae8006805b1374007402b8316001a014c4e1001d008e29e800e804314ec007401d8a7e003a00cc4fb001d005e005865e801b000c010400b8012023400780070012005c0c584dd001a00645f48d5d0016065c00e8abf18aa1bbc0d586e50d36283413d805e8033003c0038017001a137455c8b13005100360078003004e005c26e800d0016007455c837913360062005c0070012000c007800d004e) (ReplayFast.packedGroup 2 0x12802b002a000c0008027008601140128059003500060018001004e010401b8081008a01740128047005e021409380cb0192005c01f8cee8003000c000801f0075000e00c8003163a2c5c63e8c5f000a0144011801d1d3606b40198024800b000c58e8c7d00922c5c62f8005007a006400580250052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h44 h60 h64 h80 h94 h109 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u108 := (R u44 Z2223 44)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z2639 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u44 Z580 44),Z3397,(R u44 Z580 44),(R u44 Z580 44)⟩,Z1243,Z1949⟩,⟨⟨Z160,Z2810,Z160,Z160⟩,⟨(R u80 Z808 80),Z3540,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1406,Z2071⟩,⟨⟨Z275,(R (R Z3047 u121 121) u124 124),Z275,Z275⟩,⟨Z971,Z3732,Z971,Z971⟩,Z1567,(R u44 Z2245 44)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3240,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1105,Z3868,Z1105,Z1105⟩,Z1771,Z2418⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2693 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z640 u9 9),Z3437,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1288,(R Z1975 u118 118)⟩,⟨⟨Z187,Z2832,Z187,Z187⟩,⟨(R u80 Z825 80),Z3578,(R u80 Z825 80),(R u80 Z825 80)⟩,(R Z1443 u124 124),Z2117⟩,⟨⟨Z294,Z3108,Z294,Z294⟩,⟨Z1005,Z3767,Z1005,Z1005⟩,Z1589,Z2337⟩,⟨⟨Z471,Z3298,Z471,Z471⟩,⟨(R Z1144 u118 118),Z3884,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1808,(R u80 Z2481 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z691,Z3464,Z691,Z691⟩,(R u89 Z1324 89),Z2004⟩,⟨⟨(R u1 Z213 1),Z2886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z906 u17 17),Z3619,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u89 Z1486 89),Z2170⟩,⟨⟨Z315,Z3165,Z315,Z315⟩,⟨(R Z1037 u116 116),Z3813,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2368⟩,⟨⟨Z501,Z3321,Z501,Z501⟩,⟨Z1175,Z3915,Z1175,Z1175⟩,(R Z1867 u116 116),(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2789,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z740,Z3512,Z740,Z740⟩,(R u89 Z1370 89),Z2028⟩,⟨⟨Z251,Z2990,Z251,Z251⟩,⟨Z941,Z3672,Z941,Z941⟩,Z1516,(R Z2221 u108 108)⟩,⟨⟨Z342,(R Z3207 u94 94),Z342,Z342⟩,⟨(R Z1068 u17 17),Z3849,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1737 u33 33),Z2391⟩,⟨⟨(R Z538 u9 9),Z3341,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1198,Z1901,(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z2643 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z602 80),Z3417,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1248,Z1954⟩,⟨⟨Z174,Z2817,Z174,Z174⟩,⟨(R u80 Z813 80),Z3555,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1411,Z2075⟩,⟨⟨Z282,(R u60 (R u44 Z3055 44) 60),Z282,Z282⟩,⟨(R Z983 u81 81),Z3745,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1571,(R u41 Z2283 41)⟩,⟨⟨(R u80 Z381 80),Z3251,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1116 u24 24),Z3872,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1784,Z2428⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2700 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z652,Z3446,Z652,Z652⟩,(R u25 Z1293 25),Z1991⟩,⟨⟨Z192,Z2839,Z192,Z192⟩,⟨(R u80 Z829 80),Z3598,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u25 Z1448 25),(R u44 (R u41 Z2121 41) 44)⟩,⟨⟨Z299,(R Z3128 u57 57),Z299,Z299⟩,⟨(R Z1014 u24 24),Z3774,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1596,Z2341⟩,⟨⟨Z476,Z3305,Z476,Z476⟩,⟨Z1148,Z3896,Z1148,Z1148⟩,(R Z1815 u97 97),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2746,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z695 u16 16),Z3491,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u25 Z1343 25),Z2016⟩,⟨⟨(R u65 Z226 65),(R Z2890 u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z921,Z3639,Z921,Z921⟩,(R Z1497 u94 94),(R u44 (R u41 Z2174 41) 44)⟩,⟨⟨Z320,Z3176,Z320,Z320⟩,⟨(R Z1041 u116 116),Z3823,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u80 Z1651 80),Z2372⟩,⟨⟨(R Z507 u73 73),Z3325,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1180,Z1871,Z2548⟩⟩,⟨⟨⟨Z139,Z2793,Z139,Z139⟩,⟨(R Z745 u16 16),Z3522,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u89 Z1381 89),Z2059⟩,⟨⟨Z258,(R (R Z2995 u121 121) u124 124),Z258,Z258⟩,⟨Z945,Z3680,Z945,Z945⟩,Z1520,(R u60 (R u44 Z2231 44) 60)⟩,⟨⟨Z346,Z3211,Z346,Z346⟩,⟨Z1076,Z3855,Z1076,Z1076⟩,Z1752,Z2398⟩,⟨⟨Z547,Z3359,Z547,Z547⟩,Z1229,(R (R Z1922 u97 97) u109 109),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2647,Z35,Z35⟩,⟨Z618,Z3425,Z618,Z618⟩,(R u25 Z1256 25),Z1961⟩,⟨⟨Z179,Z2821,Z179,Z179⟩,⟨(R u80 Z817 80),Z3561,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1425,Z2081⟩,⟨⟨Z286,(R u60 (R u44 Z3062 44) 60),Z286,Z286⟩,⟨(R Z988 u81 81),Z3758,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1579,(R u41 Z2293 41)⟩,⟨⟨(R u80 Z390 80),Z3259,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1120,Z3876,Z1120,Z1120⟩,(R Z1789 u33 33),(R u44 Z2436 44)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2720 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3452,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1297 25),Z1996⟩,⟨⟨(R u1 Z199 1),(R (R Z2862 u24 24) u64 64),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z896,Z3610,Z896,Z896⟩,(R u25 Z1458 25),(R u41 Z2126 41)⟩,⟨⟨Z304,Z3135,Z304,Z304⟩,⟨Z1018,Z3782,Z1018,Z1018⟩,Z1600,Z2345⟩,⟨⟨(R Z480 u9 9),(R Z3312 u124 124),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1166,Z3902,Z1166,Z1166⟩,(R u44 Z1833 44),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2750,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u80 Z712 80),Z3498,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u25 Z1353 25),Z2020⟩,⟨⟨(R u65 Z233 65),(R u60 Z2957 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z925,Z3649,Z925,Z925⟩,Z1508,(R u41 Z2184 41)⟩,⟨⟨Z330,(R Z3180 u64 64),Z330,Z330⟩,⟨Z1046,Z3828,Z1046,Z1046⟩,Z1723,Z2382⟩,⟨⟨Z512,Z3330,Z512,Z512⟩,Z1189,Z1880,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨Z148,Z2797,Z148,Z148⟩,⟨(R Z749 u16 16),Z3528,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1394,Z2063⟩,⟨⟨Z262,(R u60 Z3005 60),Z262,Z262⟩,⟨Z955,Z3688,Z955,Z955⟩,Z1556,(R u44 Z2236 44)⟩,⟨⟨Z350,Z3231,Z350,Z350⟩,⟨Z1084,Z3859,Z1084,Z1084⟩,Z1756,Z2402⟩,⟨⟨(R Z559 u73 73),Z3376,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1233,Z1933,(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2686 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z628,Z3432,Z628,Z628⟩,(R u89 Z1272 89),(R Z1971 u118 118)⟩,⟨⟨Z183,Z2828,Z183,Z183⟩,⟨(R u80 Z821 80),Z3570,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1432,(R u41 Z2090 41)⟩,⟨⟨Z290,(R u60 (R u44 Z3072 44) 60),Z290,Z290⟩,⟨Z993,Z3762,Z993,Z993⟩,Z1585,Z2329⟩,⟨⟨(R u80 Z396 80),Z3263,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1127,Z3880,Z1127,Z1127⟩,Z1798,(R u80 Z2470 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2731 u118 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z680,Z3458,Z680,Z680⟩,(R u89 Z1317 89),(R Z2000 u40 40)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z901,Z3615,Z901,Z901⟩,(R u25 Z1466 25),(R u105 Z2151 105)⟩,⟨⟨Z308,(R (R Z3156 u109 109) u121 121),Z308,Z308⟩,⟨Z1026,Z3803,Z1026,Z1026⟩,(R (R Z1628 u24 24) u64 64),Z2349⟩,⟨⟨Z496,Z3317,Z496,Z496⟩,⟨(R Z1171 u24 24),Z3908,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1851,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z736,Z3505,Z736,Z736⟩,(R u25 Z1357 25),Z2024⟩,⟨⟨Z244,(R u60 Z2962 60),Z244,Z244⟩,⟨(R Z932 u81 81),Z3665,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1512,(R u105 Z2208 105)⟩,⟨⟨Z334,Z3185,Z334,Z334⟩,⟨(R Z1063 u17 17),Z3832,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1731,Z2387⟩,⟨⟨Z529,Z3335,Z529,Z529⟩,Z1193,(R Z1894 u33 33),(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z154,Z2804,Z154,Z154⟩,⟨(R u80 Z804 80),Z3534,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1402,Z2067⟩,⟨⟨Z266,Z3042,Z266,Z266⟩,⟨Z967,Z3703,Z967,Z967⟩,Z1560,(R u60 (R u44 Z2240 44) 60)⟩,⟨⟨Z354,(R Z3235 u64 64),Z354,Z354⟩,⟨Z1101,Z3864,Z1101,Z1101⟩,(R Z1762 u97 97),Z2414⟩,⟨⟨Z565,Z3392,Z565,Z565⟩,Z1238,(R Z1945 u40 40),Z2634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2640,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u44 Z581 44),Z3399,(R u44 Z581 44),(R u44 Z581 44)⟩,Z1245,(R Z1950 u40 40)⟩,⟨⟨Z161,Z2813,Z161,Z161⟩,⟨(R u80 Z809 80),Z3542,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u60 Z1407 60),Z2072⟩,⟨⟨Z276,(R (R Z3048 u121 121) u124 124),Z276,Z276⟩,⟨Z972,Z3733,Z972,Z972⟩,Z1568,(R u41 Z2277 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3241,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1113,Z3869,Z1113,Z1113⟩,Z1772,Z2425⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2694 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z643 u9 9),Z3439,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1289 25),(R Z1976 u118 118)⟩,⟨⟨Z188,Z2833,Z188,Z188⟩,⟨(R u80 Z826 80),Z3591,(R u80 Z826 80),(R u80 Z826 80)⟩,(R Z1445 u124 124),(R u44 (R u41 Z2118 41) 44)⟩,⟨⟨Z295,Z3109,Z295,Z295⟩,⟨(R Z1010 u24 24),Z3769,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1593,Z2338⟩,⟨⟨Z472,Z3299,Z472,Z472⟩,⟨(R (R Z1145 u94 94) u118 118),Z3885,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1809,(R Z2482 u108 108)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2743,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z692 u16 16),Z3465,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1340 u94 94),Z2009⟩,⟨⟨Z218,(R (R Z2887 u116 116) u118 118),Z218,Z218⟩,⟨(R Z907 u17 17),Z3620,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1490 89),(R u44 (R u41 Z2171 41) 44)⟩,⟨⟨Z317,Z3167,Z317,Z317⟩,⟨(R Z1038 u116 116),Z3814,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u80 Z1638 80),Z2369⟩,⟨⟨Z502,Z3322,Z502,Z502⟩,⟨Z1176,Z3916,Z1176,Z1176⟩,(R (R Z1868 u108 108) u116 116),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2790,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z741,Z3514,Z741,Z741⟩,(R u89 Z1371 89),Z2029⟩,⟨⟨Z255,Z2991,Z255,Z255⟩,⟨Z942,Z3675,Z942,Z942⟩,Z1517,(R u44 Z2228 44)⟩,⟨⟨Z343,(R (R Z3208 u94 94) u118 118),Z343,Z343⟩,⟨Z1070,Z3852,Z1070,Z1070⟩,Z1749,Z2392⟩,⟨⟨Z544,Z3343,Z544,Z544⟩,Z1199,Z1907,(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z603 80),Z3418,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1251,Z1955⟩,⟨⟨Z175,Z2818,Z175,Z175⟩,⟨(R u80 Z814 80),Z3557,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u60 Z1412 60),Z2076⟩,⟨⟨Z283,(R u60 Z3056 60),Z283,Z283⟩,⟨(R Z984 u81 81),Z3753,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1572,(R u41 Z2287 41)⟩,⟨⟨Z382,Z3252,Z382,Z382⟩,⟨(R Z1117 u24 24),Z3873,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z1786 u33 33),(R Z2430 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2705,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z658,Z3447,Z658,Z658⟩,(R u25 Z1294 25),Z1992⟩,⟨⟨Z193,Z2840,Z193,Z193⟩,⟨Z883,Z3601,Z883,Z883⟩,(R u25 Z1452 25),(R u41 Z2122 41)⟩,⟨⟨Z300,(R Z3130 u57 57),Z300,Z300⟩,⟨(R Z1015 u24 24),Z3776,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1597,Z2342⟩,⟨⟨Z477,Z3306,Z477,Z477⟩,⟨Z1160,Z3897,Z1160,Z1160⟩,(R Z1817 u97 97),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2747,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z697 u16 16),Z3493,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u25 Z1344 25),Z2017⟩,⟨⟨(R u65 Z227 65),(R Z2891 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z922,Z3641,Z922,Z922⟩,Z1502,(R u41 Z2181 41)⟩,⟨⟨Z326,Z3177,Z326,Z326⟩,⟨Z1042,Z3824,Z1042,Z1042⟩,(R u80 Z1652 80),Z2373⟩,⟨⟨(R Z508 u73 73),Z3326,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1185,Z1873,(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z141,Z2794,Z141,Z141⟩,⟨(R Z746 u16 16),Z3524,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1382 89),Z2060⟩,⟨⟨Z259,(R (R Z2996 u121 121) u124 124),Z259,Z259⟩,⟨Z946,Z3682,Z946,Z946⟩,Z1525,(R u60 (R u44 Z2233 44) 60)⟩,⟨⟨Z347,Z3223,Z347,Z347⟩,⟨Z1077,Z3856,Z1077,Z1077⟩,Z1753,Z2399⟩,⟨⟨Z548,Z3361,Z548,Z548⟩,Z1230,(R (R Z1923 u97 97) u109 109),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u60 Z2648 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z620,Z3427,Z620,Z620⟩,(R u25 Z1257 25),Z1963⟩,⟨⟨Z180,Z2822,Z180,Z180⟩,⟨(R u80 Z818 80),Z3564,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1426,Z2082⟩,⟨⟨Z287,(R u60 (R u44 Z3066 44) 60),Z287,Z287⟩,⟨Z989,Z3759,Z989,Z989⟩,Z1581,(R u41 Z2294 41)⟩,⟨⟨Z391,Z3260,Z391,Z391⟩,⟨(R Z1121 u24 24),Z3877,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1791 u33 33),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2724 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z671,Z3454,Z671,Z671⟩,(R u25 Z1298 25),Z1997⟩,⟨⟨(R u1 Z200 1),(R (R Z2863 u24 24) u40 40),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z897,Z3612,Z897,Z897⟩,(R u25 Z1459 25),(R u41 Z2127 41)⟩,⟨⟨Z305,Z3140,Z305,Z305⟩,⟨Z1020,Z3783,Z1020,Z1020⟩,Z1602,Z2346⟩,⟨⟨(R Z481 u9 9),(R Z3313 u124 124),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1168,Z3903,Z1168,Z1168⟩,(R Z1841 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z113,Z2751,Z113,Z113⟩,⟨(R Z722 u94 94),Z3500,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u25 Z1354 25),Z2021⟩,⟨⟨(R u65 Z237 65),(R u60 Z2958 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z926,Z3651,Z926,Z926⟩,Z1509,(R u41 Z2185 41)⟩,⟨⟨Z331,(R Z3181 u64 64),Z331,Z331⟩,⟨Z1051,Z3829,Z1051,Z1051⟩,Z1724,Z2384⟩,⟨⟨Z517,Z3331,Z517,Z517⟩,Z1190,Z1881,Z2575⟩⟩,⟨⟨⟨Z149,Z2801,Z149,Z149⟩,⟨(R u80 Z755 80),Z3530,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1399,Z2064⟩,⟨⟨Z263,(R u60 Z3006 60),Z263,Z263⟩,⟨Z956,Z3697,Z956,Z956⟩,Z1557,(R u60 (R u44 Z2237 44) 60)⟩,⟨⟨Z351,(R Z3232 u64 64),Z351,Z351⟩,⟨(R Z1093 u81 81),Z3860,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1757,Z2403⟩,⟨⟨(R Z561 u73 73),Z3378,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1234,Z1934,(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2687 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z633,Z3433,Z633,Z633⟩,(R u89 Z1273 89),Z1972⟩,⟨⟨Z184,Z2829,Z184,Z184⟩,⟨(R u80 Z822 80),Z3572,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1434,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z291,(R (R u60 Z3074 60) u64 64),Z291,Z291⟩,⟨Z998,Z3763,Z998,Z998⟩,Z1586,Z2331⟩,⟨⟨Z402,Z3292,Z402,Z402⟩,⟨Z1133,Z3881,Z1133,Z1133⟩,Z1799,(R u80 Z2471 80)⟩⟩,⟨⟨⟨Z87,Z2736,Z87,Z87⟩,⟨Z681,Z3460,Z681,Z681⟩,(R u89 Z1318 89),(R Z2001 u40 40)⟩,⟨⟨(R u1 Z207 1),Z2874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z902,Z3616,Z902,Z902⟩,Z1471,(R u105 Z2152 105)⟩,⟨⟨Z309,(R (R Z3157 u109 109) u121 121),Z309,Z309⟩,⟨Z1027,Z3806,Z1027,Z1027⟩,(R (R Z1629 u16 16) u64 64),Z2354⟩,⟨⟨Z497,Z3318,Z497,Z497⟩,⟨(R Z1172 u24 24),Z3909,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1857,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2757,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z737,Z3506,Z737,Z737⟩,Z1366,Z2025⟩,⟨⟨Z247,Z2965,Z247,Z247⟩,⟨(R Z933 u81 81),Z3666,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1513,(R u105 Z2210 105)⟩,⟨⟨Z336,Z3187,Z336,Z336⟩,⟨(R Z1064 u17 17),Z3842,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1732,Z2388⟩,⟨⟨Z530,Z3337,Z530,Z530⟩,Z1195,(R Z1896 u33 33),(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z155,Z2805,Z155,Z155⟩,⟨(R u80 Z805 80),Z3536,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u60 Z1403 60),Z2068⟩,⟨⟨Z267,Z3043,Z267,Z267⟩,⟨Z968,Z3704,Z968,Z968⟩,Z1561,(R u44 Z2241 44)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3236 u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1102,Z3865,Z1102,Z1102⟩,(R Z1763 u97 97),Z2415⟩,⟨⟨Z567,Z3393,Z567,Z567⟩,Z1239,(R Z1946 u40 40),Z2635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z586 u16 16),Z3412,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1246,Z1951⟩,⟨⟨Z165,Z2815,Z165,Z165⟩,⟨(R u80 Z810 80),Z3543,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u60 Z1409 60),Z2073⟩,⟨⟨Z277,(R (R Z3049 u121 121) u124 124),Z277,Z277⟩,⟨Z979,Z3735,Z979,Z979⟩,Z1569,(R u41 Z2281 41)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3247,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1114,Z3870,Z1114,Z1114⟩,Z1774,Z2426⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2698 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z644 u9 9),Z3441,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1290 25),Z1977⟩,⟨⟨Z189,Z2834,Z189,Z189⟩,⟨(R u80 Z827 80),Z3595,(R u80 Z827 80),(R u80 Z827 80)⟩,(R Z1446 u124 124),(R u44 (R u41 Z2119 41) 44)⟩,⟨⟨Z297,Z3113,Z297,Z297⟩,⟨(R Z1011 u24 24),Z3771,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1594,Z2339⟩,⟨⟨Z474,Z3300,Z474,Z474⟩,⟨(R (R Z1146 u94 94) u118 118),Z3886,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1810,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2744,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z693 u16 16),Z3467,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1341,Z2014⟩,⟨⟨(R u65 Z221 65),(R (R Z2888 u116 116) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z908 u17 17),Z3632,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1491 89),(R u44 (R u41 Z2172 41) 44)⟩,⟨⟨Z318,Z3168,Z318,Z318⟩,⟨(R Z1039 u116 116),Z3821,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u80 Z1640 80),Z2370⟩,⟨⟨Z503,Z3323,Z503,Z503⟩,Z1177,(R (R Z1869 u108 108) u116 116),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2791,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z742,Z3515,Z742,Z742⟩,(R u89 Z1378 89),Z2057⟩,⟨⟨Z256,(R (R Z2993 u121 121) u124 124),Z256,Z256⟩,⟨Z943,Z3677,Z943,Z943⟩,Z1518,(R u60 (R u44 Z2229 44) 60)⟩,⟨⟨Z344,(R (R Z3209 u94 94) u118 118),Z344,Z344⟩,⟨Z1071,Z3853,Z1071,Z1071⟩,Z1750,Z2396⟩,⟨⟨Z545,Z3347,Z545,Z545⟩,Z1200,Z1913,(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z2645 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z608 80),Z3420,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1252,Z1957⟩,⟨⟨Z176,Z2819,Z176,Z176⟩,⟨(R u80 Z815 80),Z3559,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u60 Z1413 60),Z2078⟩,⟨⟨Z284,(R u60 (R u44 Z3060 44) 60),Z284,Z284⟩,⟨(R Z985 u81 81),Z3755,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1573,(R u41 Z2288 41)⟩,⟨⟨(R u80 Z384 80),Z3253,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1118 u24 24),Z3874,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1787 u33 33),(R Z2434 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2718 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z667 u73 73) u109 109),Z3449,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u25 Z1295 25),Z1993⟩,⟨⟨Z194,Z2841,Z194,Z194⟩,⟨Z894,Z3608,Z894,Z894⟩,(R u25 Z1453 25),(R u41 Z2124 41)⟩,⟨⟨Z302,(R Z3131 u57 57),Z302,Z302⟩,⟨Z1016,Z3778,Z1016,Z1016⟩,Z1598,Z2343⟩,⟨⟨Z478,Z3310,Z478,Z478⟩,⟨Z1161,Z3898,Z1161,Z1161⟩,Z1818,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2748,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u80 Z698 80),Z3495,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u25 Z1345 25),Z2018⟩,⟨⟨(R u65 Z231 65),(R (R Z2892 u116 116) u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z923,Z3644,Z923,Z923⟩,Z1503,(R u41 Z2182 41)⟩,⟨⟨Z328,Z3178,Z328,Z328⟩,⟨Z1044,Z3826,Z1044,Z1044⟩,(R Z1654 u94 94),Z2375⟩,⟨⟨(R Z509 u73 73),Z3327,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1186,Z1874,(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z146,Z2795,Z146,Z146⟩,⟨(R Z747 u16 16),Z3525,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1383 89),Z2061⟩,⟨⟨Z260,Z2999,Z260,Z260⟩,⟨Z953,Z3684,Z953,Z953⟩,Z1553,(R u44 Z2234 44)⟩,⟨⟨Z348,Z3225,Z348,Z348⟩,⟨Z1078,Z3857,Z1078,Z1078⟩,Z1754,Z2400⟩,⟨⟨Z555,Z3370,Z555,Z555⟩,Z1231,Z1924,(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2681,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z621,Z3428,Z621,Z621⟩,(R u25 Z1261 25),Z1965⟩,⟨⟨Z181,Z2823,Z181,Z181⟩,⟨(R u80 Z819 80),Z3566,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1428,(R u41 Z2085 41)⟩,⟨⟨Z288,(R u60 Z3067 60),Z288,Z288⟩,⟨Z991,Z3760,Z991,Z991⟩,Z1583,(R u41 Z2295 41)⟩,⟨⟨(R u80 Z393 80),Z3261,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1122,Z3878,Z1122,Z1122⟩,Z1796,Z2464⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2725 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z676,Z3455,Z676,Z676⟩,Z1314,(R Z1998 u40 40)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z899,Z3613,Z899,Z899⟩,(R u25 Z1464 25),(R u105 Z2148 105)⟩,⟨⟨Z306,Z3146,Z306,Z306⟩,⟨Z1021,Z3787,Z1021,Z1021⟩,Z1606,Z2347⟩,⟨⟨(R Z483 u9 9),(R Z3315 u124 124),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1169 u24 24),Z3904,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1845,Z2522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2752,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z724,Z3501,Z724,Z724⟩,(R u25 Z1355 25),Z2022⟩,⟨⟨(R u65 Z238 65),(R u60 Z2959 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z927,Z3654,Z927,Z927⟩,Z1510,(R u41 Z2186 41)⟩,⟨⟨Z332,(R Z3182 u64 64),Z332,Z332⟩,⟨Z1056,Z3830,Z1056,Z1056⟩,Z1725,Z2385⟩,⟨⟨Z518,Z3332,Z518,Z518⟩,Z1191,Z1886,(R u49 Z2576 49)⟩⟩,⟨⟨⟨Z152,Z2802,Z152,Z152⟩,⟨(R u80 Z756 80),Z3531,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1400,Z2065⟩,⟨⟨Z264,(R u60 Z3009 60),Z264,Z264⟩,⟨(R Z960 u17 17),Z3699,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1558,(R u44 Z2238 44)⟩,⟨⟨Z352,(R Z3233 u64 64),Z352,Z352⟩,⟨(R Z1094 u81 81),Z3861,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1760 u97 97),Z2408⟩,⟨⟨(R Z562 u73 73),Z3380,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1236,Z1941,(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2688 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z634,Z3434,Z634,Z634⟩,(R u89 Z1277 89),(R Z1973 u118 118)⟩,⟨⟨Z185,Z2830,Z185,Z185⟩,⟨(R u80 Z823 80),Z3575,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1437,(R u105 Z2101 105)⟩,⟨⟨Z292,Z3105,Z292,Z292⟩,⟨Z999,Z3764,Z999,Z999⟩,Z1587,Z2332⟩,⟨⟨Z459,Z3293,Z459,Z459⟩,⟨(R Z1142 u94 94),Z3882,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1800,(R u80 Z2476 80)⟩⟩,⟨⟨⟨Z88,Z2737,Z88,Z88⟩,⟨Z688,Z3462,Z688,Z688⟩,(R u89 Z1322 89),(R Z2002 u40 40)⟩,⟨⟨(R u1 Z211 1),Z2875,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z903,Z3617,Z903,Z903⟩,(R u89 Z1484 89),(R u105 Z2153 105)⟩,⟨⟨Z310,Z3158,Z310,Z310⟩,⟨Z1029,Z3808,Z1029,Z1029⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2366⟩,⟨⟨Z498,Z3319,Z498,Z498⟩,⟨(R Z1173 u24 24),Z3910,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z1865 u108 108) u116 116),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z738,Z3509,Z738,Z738⟩,(R u89 Z1368 89),Z2026⟩,⟨⟨Z249,(R Z2971 u57 57),Z249,Z249⟩,⟨(R Z934 u81 81),Z3668,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1514,(R u105 Z2211 105)⟩,⟨⟨Z340,(R Z3205 u118 118),Z340,Z340⟩,⟨(R Z1065 u17 17),Z3847,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z1734 u33 33),Z2389⟩,⟨⟨Z531,Z3339,Z531,Z531⟩,Z1196,(R Z1897 u33 33),(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z158,Z2806,Z158,Z158⟩,⟨(R u80 Z806 80),Z3538,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u60 Z1404 60),Z2069⟩,⟨⟨Z270,Z3044,Z270,Z270⟩,⟨Z969,Z3706,Z969,Z969⟩,Z1562,(R u60 (R u44 Z2242 44) 60)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3238,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1103,Z3866,Z1103,Z1103⟩,Z1765,Z2416⟩,⟨⟨(R u44 Z569 44),Z3394,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1240,(R Z1947 u40 40),(R u60 Z2637 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u60 Z2642 60),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u80 Z592 80),Z3415,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1247,Z1952⟩,⟨⟨Z173,Z2816,Z173,Z173⟩,⟨(R u80 Z812 80),Z3553,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u60 Z1410 60),Z2074⟩,⟨⟨Z281,(R u60 Z3054 60),Z281,Z281⟩,⟨Z981,Z3741,Z981,Z981⟩,Z1570,(R u41 Z2282 41)⟩,⟨⟨Z380,Z3248,Z380,Z380⟩,⟨Z1115,Z3871,Z1115,Z1115⟩,Z1775,Z2427⟩⟩,⟨⟨⟨Z61,(R u49 Z2699 49),Z61,Z61⟩,⟨Z646,Z3445,Z646,Z646⟩,(R u25 Z1291 25),Z1988⟩,⟨⟨Z190,Z2836,Z190,Z190⟩,⟨(R u80 Z828 80),Z3596,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1447,(R u44 (R u41 Z2120 41) 44)⟩,⟨⟨Z298,Z3121,Z298,Z298⟩,⟨(R Z1012 u24 24),Z3773,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1595,Z2340⟩,⟨⟨Z475,Z3304,Z475,Z475⟩,⟨(R (R Z1147 u94 94) u118 118),Z3893,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R Z1814 u97 97),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2745,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z694 u16 16),Z3488,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1342 25),Z2015⟩,⟨⟨(R u65 Z225 65),(R (R Z2889 u116 116) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z920,Z3637,Z920,Z920⟩,(R u89 Z1492 89),(R u44 (R u41 Z2173 41) 44)⟩,⟨⟨Z319,Z3175,Z319,Z319⟩,⟨(R Z1040 u116 116),Z3822,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u80 Z1642 80),Z2371⟩,⟨⟨(R Z506 u73 73),Z3324,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1178,(R (R Z1870 u108 108) u116 116),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z744,Z3521,Z744,Z744⟩,(R u89 Z1380 89),Z2058⟩,⟨⟨Z257,(R (R Z2994 u121 121) u124 124),Z257,Z257⟩,⟨Z944,Z3679,Z944,Z944⟩,Z1519,(R u44 Z2230 44)⟩,⟨⟨Z345,(R (R Z3210 u94 94) u118 118),Z345,Z345⟩,⟨Z1072,Z3854,Z1072,Z1072⟩,Z1751,Z2397⟩,⟨⟨Z546,Z3351,Z546,Z546⟩,Z1228,(R (R Z1918 u97 97) u109 109),Z2600⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u60 Z2646 60),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z615 u108 108),Z3424,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1253,Z1959⟩,⟨⟨Z177,Z2820,Z177,Z177⟩,⟨(R u80 Z816 80),Z3560,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u60 Z1414 60),Z2080⟩,⟨⟨Z285,(R u60 Z3061 60),Z285,Z285⟩,⟨(R Z986 u81 81),Z3756,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1575,(R u41 Z2289 41)⟩,⟨⟨Z385,Z3258,Z385,Z385⟩,⟨(R Z1119 u24 24),Z3875,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z1788 u33 33),Z2435⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2719 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3451,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1296 25),Z1994⟩,⟨⟨(R u1 Z195 1),(R (R Z2861 u40 40) u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z895,Z3609,Z895,Z895⟩,(R u25 Z1454 25),(R u41 Z2125 41)⟩,⟨⟨Z303,Z3133,Z303,Z303⟩,⟨Z1017,Z3780,Z1017,Z1017⟩,Z1599,Z2344⟩,⟨⟨Z479,(R Z3311 u124 124),Z479,Z479⟩,⟨Z1164,Z3901,Z1164,Z1164⟩,(R u44 Z1827 44),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2749,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u80 Z708 80),Z3496,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u25 Z1352 25),Z2019⟩,⟨⟨(R u65 Z232 65),Z2946,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z924,Z3647,Z924,Z924⟩,Z1504,(R u41 Z2183 41)⟩,⟨⟨Z329,(R Z3179 u64 64),Z329,Z329⟩,⟨Z1045,Z3827,Z1045,Z1045⟩,Z1712,(R Z2378 u109 109)⟩,⟨⟨(R Z510 u73 73),Z3328,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1187,Z1875,(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z147,Z2796,Z147,Z147⟩,⟨(R Z748 u16 16),Z3527,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1392,Z2062⟩,⟨⟨Z261,(R u60 Z3004 60),Z261,Z261⟩,⟨Z954,Z3686,Z954,Z954⟩,Z1555,(R u60 (R u44 Z2235 44) 60)⟩,⟨⟨Z349,Z3227,Z349,Z349⟩,⟨Z1082,Z3858,Z1082,Z1082⟩,Z1755,Z2401⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,Z1232,Z1932,(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2682 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z622,Z3430,Z622,Z622⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1968⟩,⟨⟨Z182,Z2827,Z182,Z182⟩,⟨(R u80 Z820 80),Z3569,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1431,(R u41 Z2086 41)⟩,⟨⟨Z289,(R u60 (R u44 Z3068 44) 60),Z289,Z289⟩,⟨Z992,Z3761,Z992,Z992⟩,Z1584,Z2300⟩,⟨⟨(R u80 Z394 80),Z3262,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1124,Z3879,Z1124,Z1124⟩,Z1797,(R u80 Z2465 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2726 113),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z679,Z3456,Z679,Z679⟩,(R u89 Z1316 89),(R Z1999 u40 40)⟩,⟨⟨(R u1 Z205 1),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z900,Z3614,Z900,Z900⟩,(R u25 Z1465 25),(R u105 Z2149 105)⟩,⟨⟨Z307,(R (R Z3154 u109 109) u121 121),Z307,Z307⟩,⟨Z1023,Z3792,Z1023,Z1023⟩,(R (R Z1627 u16 16) u24 24),Z2348⟩,⟨⟨(R Z484 u9 9),(R Z3316 u124 124),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1170 u24 24),Z3907,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1848,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2753,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z735,Z3503,Z735,Z735⟩,(R u25 Z1356 25),Z2023⟩,⟨⟨(R u65 Z239 65),(R u60 Z2960 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z928,Z3660,Z928,Z928⟩,Z1511,(R u105 Z2207 105)⟩,⟨⟨Z333,(R Z3184 u64 64),Z333,Z333⟩,⟨Z1058,Z3831,Z1058,Z1058⟩,Z1730,Z2386⟩,⟨⟨Z519,Z3333,Z519,Z519⟩,Z1192,(R Z1893 u33 33),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z153,Z2803,Z153,Z153⟩,⟨Z776,Z3533,Z776,Z776⟩,(R u60 Z1401 60),Z2066⟩,⟨⟨Z265,(R Z3025 u57 57),Z265,Z265⟩,⟨(R Z962 u17 17),Z3701,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1559,(R u60 (R u44 Z2239 44) 60)⟩,⟨⟨Z353,(R Z3234 u64 64),Z353,Z353⟩,⟨Z1095,Z3862,Z1095,Z1095⟩,(R Z1761 u97 97),Z2413⟩,⟨⟨(R Z564 u73 73),Z3384,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1237,Z1944,(R u60 Z2633 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2692 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z639 u9 9),Z3436,(R Z639 u9 9),(R Z639 u9 9)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1974 u118 118)⟩,⟨⟨Z186,Z2831,Z186,Z186⟩,⟨(R u80 Z824 80),Z3577,(R u80 Z824 80),(R u80 Z824 80)⟩,(R Z1442 u124 124),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z293,Z3107,Z293,Z293⟩,⟨Z1004,Z3765,Z1004,Z1004⟩,Z1588,Z2333⟩,⟨⟨Z470,Z3294,Z470,Z470⟩,⟨(R (R Z1143 u94 94) u118 118),Z3883,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1801,(R u80 Z2477 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z689,Z3463,Z689,Z689⟩,(R u89 Z1323 89),Z2003⟩,⟨⟨(R u1 Z212 1),Z2876,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z904 u17 17),Z3618,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u89 Z1485 89),(R Z2169 u108 108)⟩,⟨⟨Z314,Z3163,Z314,Z314⟩,⟨Z1036,Z3810,Z1036,Z1036⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2367⟩,⟨⟨Z499,Z3320,Z499,Z499⟩,⟨Z1174,Z3911,Z1174,Z1174⟩,(R Z1866 u108 108),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2787,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z739,Z3510,Z739,Z739⟩,(R u89 Z1369 89),Z2027⟩,⟨⟨Z250,Z2989,Z250,Z250⟩,⟨Z936,Z3670,Z936,Z936⟩,Z1515,(R u105 Z2212 105)⟩,⟨⟨Z341,(R (R Z3206 u94 94) u118 118),Z341,Z341⟩,⟨(R Z1067 u17 17),Z3848,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1736 u33 33),Z2390⟩,⟨⟨(R Z536 u9 9),Z3340,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1197,Z1900,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z159,Z2807,Z159,Z159⟩,⟨(R u80 Z807 80),Z3539,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1405,Z2070⟩,⟨⟨Z272,(R (R Z3046 u121 121) u124 124),Z272,Z272⟩,⟨Z970,Z3725,Z970,Z970⟩,Z1563,(R u60 (R u44 Z2243 44) 60)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3239,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1104,Z3867,Z1104,Z1104⟩,Z1770,Z2417⟩,⟨⟨(R u44 Z574 44),Z3395,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1242,(R Z1948 u40 40),Z2638⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
